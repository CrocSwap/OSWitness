/* B4-1: dump the rt_sigframe records of a signal taken right after an SVE instruction (no syscall
   between), and with the SVE state discarded by a syscall first. Offsets are from the frame base
   (siginfo at 0; uc at 128). */
#define _GNU_SOURCE
#include <signal.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <ucontext.h>
#include <unistd.h>
#include <setjmp.h>

static sigjmp_buf jb;
static volatile int mode;

static void handler(int sig, siginfo_t *si, void *ctx) {
  ucontext_t *uc = ctx;
  uint8_t *frame = (uint8_t *)uc - 128;
  uint8_t *p = (uint8_t *)&uc->uc_mcontext.__reserved;
  char buf[2048]; int n = 0;
  n += snprintf(buf + n, sizeof buf - n, "mode %d sig %d mcontext@%ld records@%ld\n", mode, sig,
                (long)((uint8_t *)&uc->uc_mcontext - frame), (long)(p - frame));
  for (int i = 0; i < 8; i++) {
    uint32_t magic, size; memcpy(&magic, p, 4); memcpy(&size, p + 4, 4);
    n += snprintf(buf + n, sizeof buf - n, "  rec @%ld magic 0x%08x size %u", (long)(p - frame), magic, size);
    if (magic == 0x53564501) {
      uint16_t vl, fl; memcpy(&vl, p + 8, 2); memcpy(&fl, p + 10, 2);
      n += snprintf(buf + n, sizeof buf - n, " vl %u flags %u", vl, fl);
      if (size > 16) {
        uint64_t z0lo, z1lo; memcpy(&z0lo, p + 16, 8); memcpy(&z1lo, p + 32, 8);
        n += snprintf(buf + n, sizeof buf - n, " z0lo 0x%016llx z1lo 0x%016llx",
                      (unsigned long long)z0lo, (unsigned long long)z1lo);
      }
    }
    if (magic == 0x46508001) {  /* FPSIMD: vregs at +16 */
      uint64_t v0lo; memcpy(&v0lo, p + 16, 8);
      n += snprintf(buf + n, sizeof buf - n, " v0lo 0x%016llx", (unsigned long long)v0lo);
    }
    n += snprintf(buf + n, sizeof buf - n, "\n");
    if (magic == 0) break;
    p += size;
  }
  if (write(1, buf, n) < 0) _exit(1);
  siglongjmp(jb, 1);
}

int main(void) {
  struct sigaction sa; memset(&sa, 0, sizeof sa);
  sa.sa_sigaction = handler; sa.sa_flags = SA_SIGINFO;
  sigaction(SIGSEGV, &sa, 0);
  for (mode = 0; mode < 2; mode++) {
    if (sigsetjmp(jb, 1) == 0) {
      /* SVE instructions: z0/z1 set (fp_type becomes FP_STATE_SVE) */
      __asm__ volatile("ptrue p0.b\n\tmov z0.b, #0x5a\n\tmov z1.b, #0x3c" ::: "memory");
      if (mode == 1) getppid();          /* a syscall discards the SVE state */
      *(volatile int *)8 = 1;            /* SIGSEGV, no syscall since the SVE ops in mode 0 */
    }
  }
  return 0;
}
