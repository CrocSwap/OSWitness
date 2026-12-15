// B4 (sve-c-37a3): handler entry LR (x30) and x29 relative to the vDSO base and the frame.
// x30 at entry = __builtin_return_address(0); x29 at entry = the fp the prologue saved.
#define _GNU_SOURCE
#include <stdio.h>
#include <signal.h>
#include <string.h>
#include <stdint.h>
#include <sys/auxv.h>
static uint64_t g_lr, g_fp, g_si;
__attribute__((noinline)) static void h(int s, siginfo_t *si, void *uc){
  g_lr = (uint64_t)__builtin_return_address(0); g_fp = *(uint64_t*)__builtin_frame_address(0); g_si = (uint64_t)si; }
int main(){ struct sigaction sa; memset(&sa,0,sizeof sa); sa.sa_sigaction=h; sa.sa_flags=SA_SIGINFO; sigaction(SIGUSR1,&sa,0); raise(SIGUSR1);
 uint64_t v=getauxval(AT_SYSINFO_EHDR); printf("lr-vdso %#lx x29-frame %ld\n", g_lr-v, (long)(g_fp-g_si)); return 0; }
