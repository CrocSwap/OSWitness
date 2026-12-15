// B7 (D1622): what PSTATE.DIT / PSTATE.SSBS does EL0 see across kernel entries on GB10?
#define _GNU_SOURCE
#include <signal.h>
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include <unistd.h>
#include <time.h>
#include <sys/syscall.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <setjmp.h>

static inline uint64_t rd_dit(void){uint64_t v;__asm__ volatile("mrs %0, s3_3_c4_c2_5":"=r"(v));return (v>>24)&1;}
static inline uint64_t rd_ssbs(void){uint64_t v;__asm__ volatile("mrs %0, s3_3_c4_c2_6":"=r"(v));return (v>>12)&1;}
static inline void wr_dit(uint64_t b){uint64_t v=b<<24;__asm__ volatile("msr s3_3_c4_c2_5, %0"::"r"(v));}
static inline void wr_ssbs(uint64_t b){uint64_t v=b<<12;__asm__ volatile("msr s3_3_c4_c2_6, %0"::"r"(v));}

static volatile uint64_t h_dit=9,h_ssbs=9;
static sigjmp_buf jb;
static void h_usr(int s){(void)s;h_dit=rd_dit();h_ssbs=rd_ssbs();}
static void h_segv(int s){(void)s;h_dit=rd_dit();h_ssbs=rd_ssbs();siglongjmp(jb,1);}
static void h_usr_set(int s){(void)s;h_dit=rd_dit();wr_dit(!h_dit);wr_ssbs(!rd_ssbs());}

static void row(const char*name,uint64_t d,uint64_t s){printf("%-44s DIT=%lu SSBS=%lu\n",name,d,s);}

int main(void){
  struct sigaction sa; memset(&sa,0,sizeof sa);
  int ssbd = prctl(PR_GET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, 0,0,0);
  printf("PR_GET_SPECULATION_CTRL(SSB)=0x%x\n", ssbd);
  row("initial (after exec)", rd_dit(), rd_ssbs());
  for (int d=0; d<2; d++) for (int s=0; s<2; s++) {
    printf("--- set DIT=%d SSBS=%d at EL0\n", d, s);
    wr_dit(d); wr_ssbs(s); row("  readback", rd_dit(), rd_ssbs());
    wr_dit(d); wr_ssbs(s); syscall(SYS_getpid); row("  after syscall getpid", rd_dit(), rd_ssbs());
    wr_dit(d); wr_ssbs(s); { volatile uint64_t x=0; for (uint64_t i=0;i<300000000ull;i++) x+=i; } row("  after ~0.3s busy loop (IRQs)", rd_dit(), rd_ssbs());
    wr_dit(d); wr_ssbs(s); { struct timespec t={0,20000000}; nanosleep(&t,0);} row("  after nanosleep 20ms (ctx switch)", rd_dit(), rd_ssbs());
    sa.sa_handler=h_usr; sigaction(SIGUSR1,&sa,0);
    wr_dit(d); wr_ssbs(s); raise(SIGUSR1); row("  in SIGUSR1 handler", h_dit, h_ssbs); row("  after sigreturn", rd_dit(), rd_ssbs());
    sa.sa_handler=h_segv; sigaction(SIGSEGV,&sa,0);
    if (!sigsetjmp(jb,1)) { wr_dit(d); wr_ssbs(s); *(volatile int*)8 = 1; }
    row("  in SIGSEGV (fault) handler", h_dit, h_ssbs);
  }
  // handler changes DIT/SSBS: does sigreturn restore the thread's saved values?
  sa.sa_handler=h_usr_set; sigaction(SIGUSR2,&sa,0);
  wr_dit(1); wr_ssbs(1); raise(SIGUSR2); row("--- DIT=SSBS=1, handler flips both; after sigreturn", rd_dit(), rd_ssbs());
  return 0;
}
