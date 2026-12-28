/* SPDX-License-Identifier: Apache-2.0 */
// Measures single Linux calls against the rules, with the user's own rights: clocks, limits, scheduling, prctl and names.
// gcc -O1 -Wall -Wextra -o m info.c && ./m     Run it in an empty folder. The output on a GB10 stands beside it.
// Exit code 0: all as the rules say. "--": not measured. An agreement here is no proof that a rule is complete.
// Group 2: Query.lean, Sched.lean, Prctl.lean and StackLimit.lean.
#define _GNU_SOURCE
#include <errno.h>
#include <limits.h>
#include <sched.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/random.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef unsigned long ul;
#define HI (1UL << 32)
#define PTR(p) ((ul)(uintptr_t)(p))
#define DEAD_PID INT_MAX
#define SENTINEL 0xa5

static int bad;
static void ck(const char *name, int ok, long v) {
    printf("%s %-68s %ld\n", ok ? "ok " : "BAD", name, v);
    bad += !ok;
}
static void skip(const char *name, const char *reason) {
    printf("--  %-68s %s\n", name, reason);
}

static long raw(long n, ul a, ul b, ul c, ul d, ul e, ul f) {
    register long x8 asm("x8") = n;
    register ul x0 asm("x0") = a, x1 asm("x1") = b, x2 asm("x2") = c;
    register ul x3 asm("x3") = d, x4 asm("x4") = e, x5 asm("x5") = f;
    asm volatile("svc 0" : "+r"(x0)
                 : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5)
                 : "memory", "cc");
    return (long)x0;
}

// All these rows keep the signal state in K. Check controlled pending signals
// around every call, excluding the deliberately delivered unblocked timer.
static long sc(long n, ul a, ul b, ul c, ul d, ul e) {
    sigset_t before, after;
    sigemptyset(&before);
    sigemptyset(&after);
    int have_before = sigpending(&before) == 0;
    long v = raw(n, a, b, c, d, e, 0);
    if (have_before && sigpending(&after) == 0) {
        int changed = 0;
        for (int s = 1; s < NSIG; s++)
            if (sigismember(&before, s)<0 || sigismember(&before, s) != sigismember(&after, s)) changed = s;
        char label[80];
        snprintf(label, sizeof(label), "  syscall %ld: pending signals unchanged", n);
        ck(label, changed == 0, changed);
    } else ck("pending sample failed",0,n);
    return v;
}

// All copy-out lengths come from the Lean definitions, not sizeof libc types.
struct guarded {
    _Alignas(16) unsigned char mem[16 + 512 + 16];
};
static void reset(struct guarded *g) { memset(g->mem, SENTINEL, sizeof(g->mem)); }
static ul ptr(struct guarded *g) { return PTR(g->mem + 16); }
static int filled(const unsigned char *p, size_t len) {
    for (size_t i = 0; i < len; i++) if (p[i] != SENTINEL) return 0;
    return 1;
}
static void guard(const char *name, const struct guarded *g, size_t len) {
    ck(name, len <= 512 && filled(g->mem, 16) &&
       filled(g->mem + 16 + len, sizeof(g->mem) - 16 - len), 0);
}

static void child(const char *name, void (*fn)(void)) {
    fflush(stdout);
    pid_t p = fork();
    if (p < 0) { skip(name, "fork refused"); return; }
    if (p == 0) {
        bad = 0;
        sigset_t unblocked;
        sigemptyset(&unblocked);
        sigaddset(&unblocked,SIGALRM);
        if(sigprocmask(SIG_UNBLOCK,&unblocked,NULL)) { ck("unblock timer",0,-errno); _exit(1); }
        alarm(3);
        fn();
        fflush(stdout);
        _exit(bad > 125 ? 125 : bad);
    }
    int st;
    while (waitpid(p, &st, 0) < 0) {
        if (errno == EINTR) continue;
        ck(name,0,-errno); return;
    }
    if (WIFEXITED(st)) bad += WEXITSTATUS(st);
    else { ck(name,0,st); }
}

static void clocks(void) {
    struct guarded g;
    long v;
    // Query.lean clockGettimeRow: ret 0, 16-byte write, EINVAL/EFAULT/ENODEV.
    reset(&g);
    v = sc(SYS_clock_gettime, CLOCK_MONOTONIC | HI, ptr(&g), 0, 0, 0);
    ck("clock_gettime(MONOTONIC|HI): 0", v == 0, v);
    guard("clock_gettime 16-byte frame", &g, 16);
    ck("sample changed: clock_gettime 16-byte frame", !filled(g.mem+16,16),0);
    reset(&g);
    v = sc(SYS_clock_gettime, INT_MAX, ptr(&g), 0, 0, 0);
    ck("clock_gettime invalid clock: EINVAL", v == -EINVAL, v);
    guard("clock_gettime error frame", &g, 16);
    v = sc(SYS_clock_gettime, CLOCK_MONOTONIC, 0, 0, 0, 0);
    ck("clock_gettime NULL: EFAULT", v == -EFAULT, v);
    reset(&g);
    v = sc(SYS_clock_gettime, 16, ptr(&g), 0, 0, 0);
    ck("clock_gettime disabled aux 16: ENODEV", v == -ENODEV, v);
    guard("clock_gettime aux frame", &g, 16);

    // Query.lean clockGetresRow: ret 0, optional 16-byte write.
    reset(&g);
    v = sc(SYS_clock_getres, CLOCK_MONOTONIC | HI, ptr(&g), 0, 0, 0);
    ck("clock_getres(MONOTONIC|HI): 0", v == 0, v);
    guard("clock_getres 16-byte frame", &g, 16);
    ck("sample changed: clock_getres 16-byte frame", !filled(g.mem+16,16),0);
    v = sc(SYS_clock_getres, CLOCK_MONOTONIC, 0, 0, 0, 0);
    ck("clock_getres NULL: 0", v == 0, v);
    reset(&g);
    v = sc(SYS_clock_getres, INT_MAX, ptr(&g), 0, 0, 0);
    ck("clock_getres invalid clock: EINVAL", v == -EINVAL, v);
    guard("clock_getres error frame", &g, 16);
    v = sc(SYS_clock_getres, CLOCK_MONOTONIC, 8, 0, 0, 0);
    ck("clock_getres invalid pointer: EFAULT", v == -EFAULT, v);
    reset(&g);
    v = sc(SYS_clock_getres, 16, ptr(&g), 0, 0, 0);
    ck("clock_getres aux 16: 0", v == 0, v);
    guard("clock_getres aux frame", &g, 16);
    ck("sample changed: clock_getres aux frame", !filled(g.mem+16,16),0);
}

static void noop(int s) { (void)s; }

static void sleeps(void) {
    struct guarded g;
    struct timespec req = {0, 1000000};
    struct timespec copy = req;
    long v;
    // Query.lean clockNanosleepRow: success ret 0 and writes=[].
    reset(&g);
    v = sc(SYS_clock_nanosleep, CLOCK_MONOTONIC | HI, HI, PTR(&req), ptr(&g), 0);
    ck("clock_nanosleep low clock/flags: 0", v == 0, v);
    guard("clock_nanosleep success writes none", &g, 0);
    ck("clock_nanosleep request unchanged", !memcmp(&req, &copy, sizeof(req)), 0);
    reset(&g);
    v = sc(SYS_clock_nanosleep, CLOCK_MONOTONIC, TIMER_ABSTIME | HI, PTR(&req), ptr(&g), 0);
    ck("clock_nanosleep absolute elapsed: 0", v == 0, v);
    guard("clock_nanosleep absolute success writes none", &g, 0);

    // Query.lean clockNanosleepRow: EINVAL/EFAULT/EOPNOTSUPP/EPERM/ESRCH; only EINTR/EFAULT can write rem.
    req.tv_nsec = 1000000000L;
    reset(&g);
    v = sc(SYS_clock_nanosleep, CLOCK_MONOTONIC, 0, PTR(&req), ptr(&g), 0);
    ck("clock_nanosleep invalid timespec: EINVAL", v == -EINVAL, v);
    guard("clock_nanosleep EINVAL writes none", &g, 0);
    v = sc(SYS_clock_nanosleep, CLOCK_MONOTONIC, 0, 8, ptr(&g), 0);
    ck("clock_nanosleep bad req: EFAULT", v == -EFAULT, v);
    guard("clock_nanosleep EFAULT frame", &g, 16);
    req = (struct timespec){0, 0};
    reset(&g);
    v = sc(SYS_clock_nanosleep, CLOCK_THREAD_CPUTIME_ID, 0, PTR(&req), ptr(&g), 0);
    ck("clock_nanosleep thread CPU clock: EOPNOTSUPP", v == -EOPNOTSUPP, v);
    guard("clock_nanosleep thread CPU frame", &g, (v == -EINTR || v == -EFAULT) ? 16 : 0);

    req = (struct timespec){0, 1000000};
    reset(&g);
    v = sc(SYS_clock_nanosleep, CLOCK_BOOTTIME_ALARM, 0, PTR(&req), ptr(&g), 0);
    ck("clock_nanosleep alarm clock: EOPNOTSUPP", v == -EOPNOTSUPP, v);
    guard("clock_nanosleep alarm clock frame", &g, (v == -EINTR || v == -EFAULT) ? 16 : 0);

    // Query.lean clockNanosleepRow: EINTR permits writes=clockNanosleepWrites.
    struct sigaction sa = {.sa_handler = noop};
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGALRM, &sa, NULL) < 0) { skip("clock_nanosleep EINTR", "sigaction refused"); return; }
    struct itimerval timer = {{0,10000},{0,10000}};
    struct itimerval stop = {{0,0},{0,0}};
    req = (struct timespec){0,100000000};
    reset(&g);
    if (setitimer(ITIMER_REAL, &timer, NULL) < 0) { skip("clock_nanosleep EINTR", "timer refused"); return; }
    v = sc(SYS_clock_nanosleep, CLOCK_MONOTONIC, 0, PTR(&req), ptr(&g), 0);
    (void)setitimer(ITIMER_REAL, &stop, NULL);
    ck("clock_nanosleep interrupted: EINTR", v == -EINTR, v);
    guard("clock_nanosleep interrupted frame", &g, v == -EINTR ? 16 : 0);
    if (setitimer(ITIMER_REAL, &timer, NULL) < 0) { skip("bad rem","timer refused"); return; }
    v = sc(SYS_clock_nanosleep, CLOCK_MONOTONIC, 0, PTR(&req), 8, 0);
    (void)setitimer(ITIMER_REAL, &stop, NULL);
    ck("clock_nanosleep interrupted, bad rem: EFAULT", v == -EFAULT, v);
    skip("clock_nanosleep ESRCH", "no vanished CPU clock under test");
}

static void queries(void) {
    struct guarded g, h;
    long v;
    // Query.lean unameRow: 390-byte write, ret 0 or EFAULT.
    reset(&g);
    v = sc(SYS_uname, ptr(&g), 0,0,0,0);
    ck("uname: 0", v == 0, v);
    guard("uname 390-byte frame", &g, 390);
    ck("sample changed: uname 390-byte frame", !filled(g.mem+16,390),0);
    v = sc(SYS_uname, 8,0,0,0,0);
    ck("uname bad output: EFAULT", v == -EFAULT, v);

    // Query.lean getrusageRow: 144-byte write, 0/EINVAL/EFAULT.
    reset(&g);
    v = sc(SYS_getrusage, RUSAGE_SELF | HI, ptr(&g),0,0,0);
    ck("getrusage SELF|HI: 0", v == 0, v);
    guard("getrusage 144-byte frame", &g, 144);
    ck("sample changed: getrusage 144-byte frame", !filled(g.mem+16,144),0);
    reset(&g);
    v = sc(SYS_getrusage, (ul)(unsigned)RUSAGE_CHILDREN | HI, ptr(&g),0,0,0);
    ck("getrusage CHILDREN|HI: 0", v == 0, v);
    guard("getrusage children frame", &g, 144);
    ck("sample changed: getrusage children frame", !filled(g.mem+16,144),0);
    reset(&g);
    v = sc(SYS_getrusage, INT_MAX, ptr(&g),0,0,0);
    ck("getrusage invalid selector: EINVAL", v == -EINVAL, v);
    guard("getrusage error frame", &g, 144);
    v = sc(SYS_getrusage, RUSAGE_SELF, 8,0,0,0);
    ck("getrusage bad output: EFAULT", v == -EFAULT, v);

    // Query.lean getcpuRow: optional writes of 4 bytes at each output; EFAULT.
    reset(&g); reset(&h);
    v = sc(SYS_getcpu, ptr(&g),ptr(&h),0,0,0);
    ck("getcpu both outputs: 0", v == 0, v);
    guard("getcpu cpu frame", &g, 4);
    ck("sample changed: getcpu cpu frame", !filled(g.mem+16,4),0);
    guard("getcpu node frame", &h, 4);
    ck("sample changed: getcpu node frame", !filled(h.mem+16,4),0);
    reset(&g); reset(&h);
    v = sc(SYS_getcpu, ptr(&g),0,ptr(&h),0,0);
    ck("getcpu NULL node: 0", v == 0, v);
    guard("getcpu cpu frame with NULL node", &g, 4);
    ck("sample changed: getcpu cpu frame with NULL node", !filled(g.mem+16,4),0);
    guard("getcpu unused argument unchanged", &h, 0);
    reset(&g);
    v = sc(SYS_getcpu, 0,ptr(&g),0,0,0);
    ck("getcpu NULL cpu: 0", v == 0, v);
    guard("getcpu node frame with NULL cpu", &g, 4);
    ck("sample changed: getcpu node frame with NULL cpu", !filled(g.mem+16,4),0);
    v = sc(SYS_getcpu,0,0,0,0,0);
    ck("getcpu NULL both: 0", v == 0, v);
    reset(&g);
    v = sc(SYS_getcpu,ptr(&g),8,0,0,0);
    ck("getcpu bad node: EFAULT", v == -EFAULT, v);
    guard("getcpu partial error frame", &g, 4);
    v = sc(SYS_getcpu,8,0,0,0,0);
    ck("getcpu bad cpu: EFAULT", v == -EFAULT, v);

    // Query.lean getpidRow/gettidRow: identity return group and thread id.
    v = sc(SYS_getpid, HI,HI,HI,HI,HI);
    ck("getpid: own group id", v > 0 && v == getpid() && v == gettid(), v);
    v = sc(SYS_gettid, HI,HI,HI,HI,HI);
    ck("gettid: own single-thread id", v == getpid(), v);

    // Query.lean sysinfoRow: 112-byte write, ret 0/EFAULT.
    reset(&g);
    v = sc(SYS_sysinfo,ptr(&g),0,0,0,0);
    ck("sysinfo: 0", v == 0, v);
    guard("sysinfo 112-byte frame", &g, 112);
    ck("sample changed: sysinfo 112-byte frame", !filled(g.mem+16,112),0);
    v = sc(SYS_sysinfo,8,0,0,0,0);
    ck("sysinfo bad output: EFAULT", v == -EFAULT, v);

    // Query.lean getrandomRow / outRead: n <= count, writes confined, EAGAIN/EINTR/EINVAL/EFAULT.
    reset(&g);
    v = sc(SYS_getrandom,ptr(&g),32,GRND_NONBLOCK | HI,0,0);
    ck("getrandom flags|HI: 32", v == 32, v);
    guard("getrandom 32-byte frame", &g, 32);
    reset(&g);
    v = sc(SYS_getrandom,ptr(&g),0,GRND_NONBLOCK,0,0);
    ck("getrandom zero count: 0", v == 0, v);
    guard("getrandom zero count writes none", &g, 0);
    reset(&g);
    v = sc(SYS_getrandom,ptr(&g),32,0x80000000UL,0,0);
    ck("getrandom invalid flags: EINVAL", v == -EINVAL, v);
    guard("getrandom error frame", &g, 32);
    v = sc(SYS_getrandom,8,32,GRND_NONBLOCK,0,0);
    ck("getrandom bad output: EFAULT", v == -EFAULT, v);
    skip("getrandom EINTR/EAGAIN on unready pool", "do not deplete entropy or force unready pool");
}

struct lim { uint64_t soft, hard; };
static struct lim loadlim(const struct guarded *g) {
    struct lim x;
    memcpy(&x, g->mem + 16, sizeof(x));
    return x;
}

static void limits(void) {
    struct guarded g, h;
    long v;
    // Query.lean prlimit64Row: ret 0, optional old 16-byte write. PID and resource low bits.
    reset(&g);
    v = sc(SYS_prlimit64, HI, RLIMIT_NOFILE | HI, 0,ptr(&g),0);
    ck("prlimit64 own NOFILE|HI read: 0", v == 0, v);
    guard("prlimit64 old-limit frame", &g, 16);
    ck("sample changed: prlimit64 old-limit frame", !filled(g.mem+16,16),0);
    if (v != 0) { skip("prlimit64 further tests", "initial read refused"); return; }
    struct lim orig = loadlim(&g);
    v = sc(SYS_prlimit64,0,RLIMIT_NOFILE,0,0,0);
    ck("prlimit64 no outputs: 0", v == 0, v);

    // Query.lean prlimit64Row: EINVAL/ESRCH/EFAULT/EPERM/EACCES.
    reset(&g);
    v = sc(SYS_prlimit64,0,INT_MAX,0,ptr(&g),0);
    ck("prlimit64 invalid resource: EINVAL", v == -EINVAL, v);
    guard("prlimit64 invalid resource frame", &g, 16);
    reset(&g);
    v = sc(SYS_prlimit64,DEAD_PID,RLIMIT_NOFILE,0,ptr(&g),0);
    ck("prlimit64 nonexistent pid: ESRCH", v == -ESRCH, v);
    guard("prlimit64 nonexistent pid frame", &g, 16);
    v = sc(SYS_prlimit64,0,RLIMIT_NOFILE,8,0,0);
    ck("prlimit64 bad input: EFAULT", v == -EFAULT, v);
    v = sc(SYS_prlimit64,0,RLIMIT_NOFILE,0,8,0);
    ck("prlimit64 bad output: EFAULT", v == -EFAULT, v);
    struct lim invalid = {2,1};
    v = sc(SYS_prlimit64,0,RLIMIT_NOFILE,PTR(&invalid),0,0);
    ck("prlimit64 soft > hard: EINVAL", v == -EINVAL, v);
    // Query.lean prlimit64Row / StackLimit.lean LimitSet: can only change selected resource.
    if (orig.soft < 8) { skip("prlimit64 own lowering", "initial soft limit too low"); return; }
    reset(&h);
    v = sc(SYS_prlimit64,0,RLIMIT_CORE,0,ptr(&h),0);
    if (v != 0) { skip("prlimit64 other limit", "initial read refused"); return; }
    guard("prlimit64 initial CORE frame",&h,16);
    ck("sample changed: prlimit64 initial CORE frame", !filled(h.mem+16,16),0);
    struct lim core = loadlim(&h);
    struct lim lower = {orig.soft > 64 ? 64 : orig.soft - 1, orig.hard};
    struct lim expected=lower;
    reset(&g);
    v = sc(SYS_prlimit64,0,RLIMIT_NOFILE | HI,PTR(&lower),ptr(&g),0);
    ck("prlimit64 lower own soft limit: 0", v == 0, v);
    guard("prlimit64 lowering output frame", &g, 16);
    if (v != 0) { skip("prlimit64 lower", "refused"); return; }
    struct lim old = loadlim(&g);
    ck("prlimit64 old soft and hard values", old.soft == orig.soft && old.hard == orig.hard, (long)old.soft);
    reset(&g);
    v = sc(SYS_prlimit64,0,RLIMIT_NOFILE,0,ptr(&g),0);
    ck("prlimit64 query after lower: 0", v == 0, v);
    guard("prlimit64 readback frame", &g, 16);
    struct lim got = loadlim(&g);
    ck("prlimit64 observed lower limit", got.soft == expected.soft && got.hard == expected.hard && !memcmp(&lower,&expected,sizeof(lower)), (long)got.soft);
    reset(&g);
    v = sc(SYS_prlimit64,0,RLIMIT_CORE,0,ptr(&g),0);
    ck("prlimit64 other limit read: 0", v == 0, v);
    guard("prlimit64 other limit frame", &g, 16);
    got = loadlim(&g);
    ck("prlimit64 unrelated core limit unchanged", got.soft == core.soft && got.hard == core.hard, (long)got.soft);

    // prlimit64Row explicitly permits LimitSet on EFAULT at old pointer.
    expected.soft--;
    lower=expected;
    v = sc(SYS_prlimit64,0,RLIMIT_NOFILE,PTR(&lower),8,0);
    ck("prlimit64 lowering with bad old pointer: EFAULT", v == -EFAULT, v);
    reset(&g);
    v = sc(SYS_prlimit64,0,RLIMIT_NOFILE,0,ptr(&g),0);
    ck("prlimit64 read after EFAULT: 0", v == 0, v);
    guard("prlimit64 read after EFAULT frame", &g, 16);
    got = loadlim(&g);
    ck("prlimit64 EFAULT after setting: new soft limit",
       got.soft == expected.soft && got.hard == expected.hard && !memcmp(&lower,&expected,sizeof(lower)), (long)got.soft);
    skip("prlimit64 EPERM/EACCES on other process", "no operation on another process");
}

static void scheduling(void) {
    struct guarded g;
    long v, policy;
    // Sched.lean schedGetschedulerRow: any success, EINVAL/EPERM/ESRCH.
    policy = sc(SYS_sched_getscheduler,HI,0,0,0,0);
    ck("sched_getscheduler own pid|HI: OTHER", policy == SCHED_OTHER, policy);
    v = sc(SYS_sched_getscheduler,(ul)-1,0,0,0,0);
    ck("sched_getscheduler negative pid: EINVAL", v == -EINVAL, v);
    v = sc(SYS_sched_getscheduler,DEAD_PID,0,0,0,0);
    ck("sched_getscheduler nonexistent pid: ESRCH", v == -ESRCH, v);

    // Sched.lean schedGetparamRow: 4 bytes, 0/EINVAL/ESRCH/EFAULT.
    reset(&g);
    v = sc(SYS_sched_getparam,HI,ptr(&g),0,0,0);
    ck("sched_getparam own pid|HI: 0", v == 0, v);
    guard("sched_getparam 4-byte frame", &g, 4);
    int priority;
    memcpy(&priority, g.mem + 16, 4);
    if(policy==SCHED_OTHER) ck("OTHER priority",priority==0,priority);
    reset(&g);
    v = sc(SYS_sched_getparam,(ul)-1,ptr(&g),0,0,0);
    ck("sched_getparam negative pid: EINVAL", v == -EINVAL, v);
    guard("sched_getparam EINVAL frame", &g, 4);
    reset(&g);
    v = sc(SYS_sched_getparam,DEAD_PID,ptr(&g),0,0,0);
    ck("sched_getparam nonexistent pid: ESRCH", v == -ESRCH, v);
    guard("sched_getparam ESRCH frame", &g, 4);
    v = sc(SYS_sched_getparam,0,8,0,0,0);
    ck("sched_getparam bad output: EFAULT", v == -EFAULT, v);

    // Sched.lean schedSetschedulerRow: success 0, no writes.
    struct sched_param param = {.sched_priority = 0};
    if (policy == SCHED_OTHER && priority == 0) {
        v = sc(SYS_sched_setscheduler,HI,SCHED_OTHER | HI,PTR(&param),0,0);
        ck("sched_setscheduler original policy|HI: 0", v == 0, v);
        ck("sched_setscheduler input unchanged", param.sched_priority == 0, param.sched_priority);
    } else skip("sched_setscheduler success", "inherited policy differs from SCHED_OTHER");
    v = sc(SYS_sched_setscheduler,0,INT_MAX,PTR(&param),0,0);
    ck("sched_setscheduler invalid policy: EINVAL", v == -EINVAL, v);
    v = sc(SYS_sched_setscheduler,DEAD_PID,SCHED_OTHER,PTR(&param),0,0);
    ck("sched_setscheduler nonexistent pid: ESRCH", v == -ESRCH, v);
    v = sc(SYS_sched_setscheduler,0,SCHED_OTHER,8,0,0);
    ck("sched_setscheduler bad param: EFAULT", v == -EFAULT, v);
    if (policy == SCHED_OTHER) {
        v = sc(SYS_sched_setscheduler,0,SCHED_IDLE,PTR(&param),0,0);
        ck("sched_setscheduler own child to IDLE: 0", v == 0, v);
        if (v == 0) {
            v = sc(SYS_sched_setscheduler,0,SCHED_OTHER,PTR(&param),0,0);
            ck("sched_setscheduler leave IDLE: EPERM", v == -EPERM, v);
        }
    }

    // Sched.lean schedGetaffinityRow: bound and buffer frame.
    reset(&g);
    v = sc(SYS_sched_getaffinity,HI,512 | HI,ptr(&g),0,0);
    ck("sched_getaffinity pid/size|HI: 8 bytes on this machine", v == 8, v);
    guard("sched_getaffinity 512-byte accessible frame", &g, 512);
    if (v > 0 && v <= 512) {
        // Sched.lean schedSetaffinityRow: ret 0, no writes. Restore exactly the same allowed mask.
        unsigned char saved[512];
        memcpy(saved, g.mem + 16, 512);
        long len = v;
        guard("sched_getaffinity observed extent",&g,(size_t)len);
        ck("affinity output present",!filled(saved,(size_t)len),len);
        if(filled(saved,(size_t)len)) return;
        v = sc(SYS_sched_setaffinity,HI,(ul)len | HI,ptr(&g),0,0);
        ck("sched_setaffinity unchanged allowed CPUs: 0", v == 0, v);
        ck("sched_setaffinity mask unchanged", !memcmp(saved,g.mem + 16,512), 0);
        guard("sched_setaffinity input frame", &g, 512);
        reset(&g);
        v=sc(SYS_sched_getaffinity,0,512,ptr(&g),0,0);
        ck("affinity readback",v==len&&!memcmp(saved,g.mem+16,(size_t)len),v);
        guard("affinity readback frame",&g,(size_t)len);
    } else skip("sched_setaffinity success", "affinity read refused");
    reset(&g);
    v = sc(SYS_sched_getaffinity,0,0,ptr(&g),0,0);
    ck("sched_getaffinity zero size: EINVAL", v == -EINVAL, v);
    guard("sched_getaffinity zero size frame", &g, 0);
    v = sc(SYS_sched_getaffinity,0,512,8,0,0);
    ck("sched_getaffinity bad mask: EFAULT", v == -EFAULT, v);
    reset(&g);
    v = sc(SYS_sched_getaffinity,DEAD_PID,512,ptr(&g),0,0);
    ck("sched_getaffinity nonexistent pid: ESRCH", v == -ESRCH, v);
    guard("sched_getaffinity ESRCH frame", &g, 512);
    v = sc(SYS_sched_setaffinity,0,512,8,0,0);
    ck("sched_setaffinity bad mask: EFAULT", v == -EFAULT, v);
    reset(&g);
    memset(g.mem + 16,0,512);
    v = sc(SYS_sched_setaffinity,0,512,ptr(&g),0,0);
    ck("sched_setaffinity empty mask: EINVAL", v == -EINVAL, v);
    v = sc(SYS_sched_setaffinity,DEAD_PID,512,ptr(&g),0,0);
    ck("sched_setaffinity nonexistent pid: ESRCH", v == -ESRCH, v);

    // Sched.lean schedYieldRow identity 0; min/max rows permit any success or EINVAL.
    v = sc(SYS_sched_yield,HI,HI,HI,HI,HI);
    ck("sched_yield: 0", v == 0, v);
    v = sc(SYS_sched_get_priority_min,SCHED_OTHER | HI,0,0,0,0);
    ck("sched_get_priority_min OTHER|HI: 0", v == 0, v);
    v = sc(SYS_sched_get_priority_max,SCHED_OTHER | HI,0,0,0,0);
    ck("sched_get_priority_max OTHER|HI: 0", v == 0, v);
    v = sc(SYS_sched_get_priority_min,SCHED_FIFO | HI,0,0,0,0);
    ck("sched_get_priority_min FIFO|HI: 1", v == 1, v);
    v = sc(SYS_sched_get_priority_max,SCHED_FIFO | HI,0,0,0,0);
    ck("sched_get_priority_max FIFO|HI: 99", v == 99, v);
    v = sc(SYS_sched_get_priority_min,INT_MAX,0,0,0,0);
    ck("sched_get_priority_min invalid policy: EINVAL", v == -EINVAL, v);
    v = sc(SYS_sched_get_priority_max,INT_MAX,0,0,0,0);
    ck("sched_get_priority_max invalid policy: EINVAL", v == -EINVAL, v);
}

static void process_control(void) {
    struct guarded g;
    long v;
    // Prctl.lean prctlRow: PR_SET_DUMPABLE success only for full X1 0/1; writes=[].
    v = sc(SYS_prctl,PR_SET_DUMPABLE | HI,0,0,0,0);
    ck("prctl SET_DUMPABLE|HI 0: 0", v == 0, v);
    v = sc(SYS_prctl,PR_GET_DUMPABLE,0,0,0,0);
    ck("prctl GET_DUMPABLE after set 0", v == 0, v);
    v = sc(SYS_prctl,PR_SET_DUMPABLE,1 | HI,0,0,0);
    ck("prctl SET_DUMPABLE X1=1|HI: EINVAL", v == -EINVAL, v);
    v = sc(SYS_prctl,PR_SET_DUMPABLE,1,0,0,0);
    ck("prctl SET_DUMPABLE 1: 0", v == 0, v);
    v = sc(SYS_prctl,PR_GET_DUMPABLE,0,0,0,0);
    ck("prctl GET_DUMPABLE after set 1", v == 1, v);
    v = sc(SYS_prctl,PR_SET_DUMPABLE,2,0,0,0);
    ck("prctl SET_DUMPABLE invalid: EINVAL", v == -EINVAL, v);
    v = sc(SYS_prctl,PR_GET_DUMPABLE,0,0,0,0);
    ck("prctl GET_DUMPABLE after error unchanged", v == 1, v);

    // Prctl.lean PR_SET_NO_NEW_PRIVS: success requires X1=1 and others zero.
    v = sc(SYS_prctl,PR_SET_NO_NEW_PRIVS,1 | HI,0,0,0);
    ck("prctl SET_NO_NEW_PRIVS X1=1|HI: EINVAL", v == -EINVAL, v);
    v = sc(SYS_prctl,PR_SET_NO_NEW_PRIVS,1,HI,0,0);
    ck("prctl SET_NO_NEW_PRIVS nonzero X2: EINVAL", v == -EINVAL, v);
    v = sc(SYS_prctl,PR_SET_NO_NEW_PRIVS | HI,1,0,0,0);
    ck("prctl SET_NO_NEW_PRIVS|HI: 0", v == 0, v);
    v = sc(SYS_prctl,PR_GET_NO_NEW_PRIVS,0,0,0,0);
    ck("prctl GET_NO_NEW_PRIVS: 1", v == 1, v);
    v = sc(SYS_prctl,PR_SET_NO_NEW_PRIVS,0,0,0,0);
    ck("prctl SET_NO_NEW_PRIVS invalid zero: EINVAL", v == -EINVAL, v);
    v = sc(SYS_prctl,PR_GET_NO_NEW_PRIVS,0,0,0,0);
    ck("prctl GET_NO_NEW_PRIVS after error: 1", v == 1, v);

    // Prctl.lean PR_SET_THP_DISABLE: success 0, K unchanged (THP state abstract).
    v = sc(SYS_prctl,PR_SET_THP_DISABLE | HI,1,0,0,0);
    ck("prctl SET_THP_DISABLE|HI: 0", v == 0, v);
    v = sc(SYS_prctl,PR_SET_THP_DISABLE,1,0,1,0);
    ck("prctl SET_THP_DISABLE invalid reserved arg: EINVAL", v == -EINVAL, v);
    v = sc(SYS_prctl,PR_SET_THP_DISABLE,0,0,0,0);
    ck("prctl SET_THP_DISABLE 0: 0", v == 0, v);

    // Prctl.lean PR_GET_TAGGED_ADDR_CTRL: return opaque, no writes, K unchanged.
    v = sc(SYS_prctl,56 | HI,0,0,0,0);
    ck("prctl GET_TAGGED_ADDR_CTRL|HI: initial zero", v == 0, v);
    v = sc(SYS_prctl,56,HI,0,0,0);
    ck("prctl GET_TAGGED_ADDR_CTRL reserved arg: EINVAL", v == -EINVAL, v);

    // Prctl.lean PrctlOther: broad writes; errors in prctlErrnos.
    reset(&g);
    v = sc(SYS_prctl,PR_GET_NAME | HI,ptr(&g),0,0,0);
    ck("prctl GET_NAME|HI: 0", v == 0, v);
    guard("GET_NAME observed 16-byte frame",&g,16);
    ck("GET_NAME has terminator",memchr(g.mem+16,0,16)!=NULL,0);
    v = sc(SYS_prctl,PR_GET_NAME,8,0,0,0);
    ck("prctl GET_NAME invalid pointer: EFAULT", v == -EFAULT, v);
    v = sc(SYS_prctl,INT_MAX,0,0,0,0);
    ck("prctl invalid option: EINVAL", v == -EINVAL, v);

    // Prctl.lean PrctlSsbs: invalid selector/control preclude zero success for option 53.
    // Use invalid values only. No speculation mode change or register access.
    v = sc(SYS_prctl,53,INT_MAX,4,0,0);
    ck("prctl SET_SPEC invalid selector: ENODEV", v == -ENODEV, v);
    v = sc(SYS_prctl,53,0,INT_MAX,0,0);
    ck("prctl SET_SPEC invalid control: ERANGE", v == -ERANGE, v);
    skip("prctl SSBS successful edit", "register change not sampled");
}

int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    // Keep signals arising from a syscall observable. Timer remains unblocked.
    sigset_t s;
    sigemptyset(&s);
    sigaddset(&s,SIGIO);
    sigaddset(&s,SIGPIPE);
    sigaddset(&s,SIGXFSZ);
    if (sigprocmask(SIG_BLOCK,&s,NULL) < 0) {
        skip("pending signal setup","refused"); return 2;
    }
    clocks();
    queries();
    child("prlimit64",limits);
    child("scheduling",scheduling);
    child("prctl",process_control);
    child("clock_nanosleep",sleeps);
    printf("%s, %d bad\n",bad ? "NOT AS EXPECTED" : "all as expected",bad);
    return bad != 0;
}
