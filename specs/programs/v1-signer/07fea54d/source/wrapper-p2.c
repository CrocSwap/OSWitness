#define _GNU_SOURCE
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/syscall.h>

#include "signer_v1_filter.h"

typedef int (*nonce_fn)(unsigned char *, const unsigned char *, const unsigned char *,
                        const unsigned char *, void *, unsigned int);
typedef void *(*thread_fn)(void *);

extern int __real_secp256k1_ecdsa_sign(const void *, void *, const unsigned char *,
                                     const unsigned char *, nonce_fn, const void *);
extern int __real_pthread_create(pthread_t *, const pthread_attr_t *, thread_fn, void *);
extern void mi_option_set(int option, long value);

enum {
    purge_delay = 15,
    arena_reserve = 23,
    reserve_kib = 64 * 1024,
    stack_bytes = 64 * 1024,
    page_bytes = 4096
};

static inline long raw_call(long number, long a, long b, long c, long d, long e)
{
    register long x0 __asm__("x0") = a;
    register long x1 __asm__("x1") = b;
    register long x2 __asm__("x2") = c;
    register long x3 __asm__("x3") = d;
    register long x4 __asm__("x4") = e;
    register long x8 __asm__("x8") = number;
    __asm__ volatile("svc #0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x8)
                     : "cc", "memory");
    return x0;
}

static __attribute__((noinline, noclone, noreturn)) void v1_setup_failure(void)
{
    (void)raw_call(SYS_exit_group, 1, 0, 0, 0, 0);
    __builtin_trap();
}

static __attribute__((noinline, noclone)) long v1_full_mask(void)
{
    const uint64_t mask = ~(UINT64_C(1) << (SIGKILL - 1) |
                            UINT64_C(1) << (SIGSTOP - 1));
    register long x0 __asm__("x0") = SIG_SETMASK;
    register long x1 __asm__("x1") = (long)&mask;
    register long x2 __asm__("x2") = 0;
    register long x3 __asm__("x3") = sizeof(mask);
    register long x8 __asm__("x8") = SYS_rt_sigprocmask;
    __asm__ volatile(".local v1_full_mask_svc\nv1_full_mask_svc:\nsvc #0"
                     : "+r"(x0) : "r"(x1), "r"(x2), "r"(x3), "r"(x8) : "cc", "memory");
    return x0;
}

static __attribute__((noinline, noclone)) void prepare_process(void)
{
    /* Before anything can initialise libuv (preinit runs before every init_array constructor):
     * no io_uring, so no SQPOLL kernel thread shares the mm. */
    if (setenv("UV_USE_IO_URING", "0", 1) != 0)
        v1_setup_failure();
    if (v1_full_mask() != 0 ||
        raw_call(SYS_prctl, PR_SET_THP_DISABLE, 1, 0, 0, 0) != 0 ||
        raw_call(SYS_prctl, PR_SET_DUMPABLE, 0, 0, 0, 0) != 0)
        v1_setup_failure();

    mi_option_set(purge_delay, -1);
    mi_option_set(arena_reserve, reserve_kib);
}

__attribute__((used, section(".preinit_array")))
static void (*const preinit_policy)(void) = prepare_process;

struct worker_start {
    thread_fn entry;
    void *argument;
    atomic_int ready;
};

/* glibc clears SIGCANCEL in the worker's saved mask before its user entry.
 * Reinstall the exact raw mask before the libuv body starts. The release
 * means the caller can discard this launch record once it observes ready. */
static __attribute__((noinline, noclone)) void *v1_worker(void *opaque)
{
    struct worker_start *start = opaque;
    thread_fn entry = start->entry;
    void *argument = start->argument;
    if (v1_full_mask() != 0)
        v1_setup_failure();
    atomic_store_explicit(&start->ready, 1, memory_order_release);
    return entry(argument);
}

int __wrap_pthread_create(pthread_t *thread, const pthread_attr_t *attr,
                          thread_fn entry, void *argument)
{
    struct worker_start start = {entry, argument, ATOMIC_VAR_INIT(0)};
    const int result = __real_pthread_create(thread, attr, v1_worker, &start);
    if (result != 0)
        return result;
    while (atomic_load_explicit(&start.ready, memory_order_acquire) == 0)
        (void)raw_call(SYS_sched_yield, 0, 0, 0, 0, 0);
    return 0;
}

static __attribute__((noinline, noclone)) void v1_touch_stack(void)
{
    volatile unsigned char pages[stack_bytes];
    for (size_t offset = 0; offset < sizeof(pages); offset += page_bytes)
        pages[offset] = 0;
    pages[sizeof(pages) - 1] = 0;
}

static __attribute__((noinline, noclone)) void v1_seal(void)
{
    const struct sock_fprog program = {
        .len = sizeof(v1_filter) / sizeof(v1_filter[0]),
        .filter = (struct sock_filter *)v1_filter,
    };
    /* glibc's first pthread_create (late_init) unblocks SIGCANCEL and SIGSETXID on this thread;
     * the raw mask re-blocks every blockable signal before the signing window. */
    if (v1_full_mask() != 0 ||
        raw_call(SYS_mlockall, MCL_CURRENT | MCL_FUTURE, 0, 0, 0, 0) != 0 ||
        raw_call(SYS_prctl, PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 ||
        raw_call(SYS_seccomp, SECCOMP_SET_MODE_FILTER, SECCOMP_FILTER_FLAG_TSYNC,
                 (long)&program, 0, 0) != 0)
        v1_setup_failure();
}

/* This handoff starts after the selected signer's real RET. Descriptor 1
 * is the pre-opened result channel. The deployed fixture writes 64 raw bytes. */
static __attribute__((noinline, noclone, noreturn)) void v1_finish(int result, const void *signature)
{
    const unsigned char *next = signature;
    size_t remaining = 64;
    if (result != 1)
        v1_setup_failure();
    while (remaining != 0) {
        const long written = raw_call(SYS_write, 1, (long)next, (long)remaining, 0, 0);
        if (written <= 0 || (size_t)written > remaining)
            v1_setup_failure();
        next += (size_t)written;
        remaining -= (size_t)written;
    }
    (void)raw_call(SYS_exit_group, 0, 0, 0, 0, 0);
    __builtin_trap();
}

/* CT2.R0-R4: after each signing call returns, clear every caller-saved GPR except the result in
 * x0 (x1-x18), the condition flags, V0-V31 and FPSR before the wrapper continues. The image has no
 * SVE instruction, so no SVE state exists to clear (NEON writes zero the upper Z bits). */
static inline __attribute__((always_inline)) void v1_scrub_registers(void)
{
    __asm__ volatile(
        "mov x1, xzr\n"
        "mov x2, xzr\n"
        "mov x3, xzr\n"
        "mov x4, xzr\n"
        "mov x5, xzr\n"
        "mov x6, xzr\n"
        "mov x7, xzr\n"
        "mov x8, xzr\n"
        "mov x9, xzr\n"
        "mov x10, xzr\n"
        "mov x11, xzr\n"
        "mov x12, xzr\n"
        "mov x13, xzr\n"
        "mov x14, xzr\n"
        "mov x15, xzr\n"
        "mov x16, xzr\n"
        "mov x17, xzr\n"
        "mov x18, xzr\n"
        "msr nzcv, xzr\n"
        "movi v0.16b, #0\n"
        "movi v1.16b, #0\n"
        "movi v2.16b, #0\n"
        "movi v3.16b, #0\n"
        "movi v4.16b, #0\n"
        "movi v5.16b, #0\n"
        "movi v6.16b, #0\n"
        "movi v7.16b, #0\n"
        "movi v8.16b, #0\n"
        "movi v9.16b, #0\n"
        "movi v10.16b, #0\n"
        "movi v11.16b, #0\n"
        "movi v12.16b, #0\n"
        "movi v13.16b, #0\n"
        "movi v14.16b, #0\n"
        "movi v15.16b, #0\n"
        "movi v16.16b, #0\n"
        "movi v17.16b, #0\n"
        "movi v18.16b, #0\n"
        "movi v19.16b, #0\n"
        "movi v20.16b, #0\n"
        "movi v21.16b, #0\n"
        "movi v22.16b, #0\n"
        "movi v23.16b, #0\n"
        "movi v24.16b, #0\n"
        "movi v25.16b, #0\n"
        "movi v26.16b, #0\n"
        "movi v27.16b, #0\n"
        "movi v28.16b, #0\n"
        "movi v29.16b, #0\n"
        "movi v30.16b, #0\n"
        "movi v31.16b, #0\n"
        "msr fpsr, xzr\n"
        ::: "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17", "x18",
          "v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7", "v8", "v9", "v10", "v11", "v12", "v13", "v14", "v15", "v16", "v17", "v18", "v19", "v20", "v21", "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29", "v30", "v31", "cc");
}

int __wrap_secp256k1_ecdsa_sign(const void *context, void *signature,
                              const unsigned char *message, const unsigned char *secret,
                              nonce_fn nonce, const void *nonce_data)
{
    const unsigned char warm_message[32] = {0};
    const unsigned char warm_secret[32] = {[31] = 1};
    unsigned char warm_signature[64];
    const int warm = __real_secp256k1_ecdsa_sign(context, warm_signature, warm_message,
                                               warm_secret, 0, 0);
    v1_scrub_registers();
    if (warm != 1)
        v1_setup_failure();
    v1_touch_stack();
    v1_seal();
    const int result = __real_secp256k1_ecdsa_sign(context, signature, message, secret, nonce, nonce_data);
    v1_scrub_registers();
    v1_finish(result, signature);
}

/* D1657 probe P2: initialize_libuv is a no-op. */
void __wrap_initialize_libuv(void);
void __wrap_initialize_libuv(void) {}
