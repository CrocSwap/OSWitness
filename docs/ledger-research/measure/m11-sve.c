/* m11-sve: which sve_context record does arm64 Linux write in a signal frame?
   A: syscall then fault (no SVE). B: SVE insn then fault, no syscall between.
   C: SVE insn, syscall, fault. D: glibc memcpy (ifunc) then fault, no syscall between. */
#define _GNU_SOURCE
#include <signal.h>
#include <setjmp.h>
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#include <ucontext.h>
#include <asm/sigcontext.h>
#include <sys/auxv.h>

static sigjmp_buf env;
static volatile uint32_t rec_magic[16], rec_size[16], nrec, sve_vl, sve_size, sve_flags, total;

static void h(int sig, siginfo_t *si, void *uc_) {
  ucontext_t *uc = uc_;
  unsigned char *p = (unsigned char *)uc->uc_mcontext.__reserved;
  nrec = 0; sve_size = 0; sve_vl = 0; sve_flags = 0; total = 0;
  for (;;) {
    struct _aarch64_ctx *c = (void *)p;
    rec_magic[nrec] = c->magic; rec_size[nrec] = c->size; nrec++;
    if (c->magic == 0) break;
    if (c->magic == SVE_MAGIC) { struct sve_context *s = (void *)c; sve_size = c->size; sve_vl = s->vl; sve_flags = s->flags; }
    total += c->size; p += c->size;
    if (nrec >= 16) break;
  }
  siglongjmp(env, 1);
}

static void report(const char *name) {
  printf("%s: sve_context size %u vl %u flags %u; records:", name, sve_size, sve_vl, sve_flags);
  for (unsigned i = 0; i < nrec; i++) printf(" %08x/%u", rec_magic[i], rec_size[i]);
  printf(" (sum %u)\n", total);
}

static char a[1 << 16], b[1 << 16];

#include <stdlib.h>
int main(int argc, char **argv) {
  char which = argc > 1 ? argv[1][0] : '*';
  struct sigaction sa = {0}; sa.sa_sigaction = h; sa.sa_flags = SA_SIGINFO; sigaction(SIGSEGV, &sa, 0);
  printf("HWCAP_SVE %d; rdvl bytes ", !!(getauxval(AT_HWCAP) & HWCAP_SVE));
  if (which == '*') { long vl; __asm__ volatile("rdvl %0, #1" : "=r"(vl)); printf("%ld\n", vl); } else printf("(no rdvl)\n");
  if (which=='*'||which=='A') {
  if (!sigsetjmp(env, 1)) __asm__ volatile("mov x8, #172\n svc #0\n mov x9, #0\n ldr x10, [x9]" ::: "x0","x8","x9","x10","memory");
  report("A syscall,fault");
  }
  if (which=='*'||which=='B') {
  if (!sigsetjmp(env, 1)) __asm__ volatile("ptrue p0.b\n dup z0.b, #0x5a\n mov x9, #0\n ldr x10, [x9]" ::: "x9","x10","p0","z0","memory");
  report("B sve,fault");
  }
  if (which=='*'||which=='C') {
  if (!sigsetjmp(env, 1)) __asm__ volatile("ptrue p0.b\n dup z0.b, #0x5a\n mov x8, #172\n svc #0\n mov x9, #0\n ldr x10, [x9]" ::: "x0","x8","x9","x10","p0","z0","memory");
  report("C sve,syscall,fault");
  }
  if (which=='*'||which=='D') {
  if (!sigsetjmp(env, 1)) { memset(b, 7, sizeof b); __asm__ volatile("mov x8, #172\n svc #0" ::: "x0","x8","memory"); memcpy(a, b, sizeof a); __asm__ volatile("mov x9, #0\n ldr x10, [x9]" ::: "x9","x10","memory"); }
  report("D syscall,memcpy,fault");
  }
  return 0;
}
