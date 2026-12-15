// B7: does seccomp(SET_MODE_FILTER, TSYNC) without SPEC_ALLOW change user PSTATE.SSBS on GB10?
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <unistd.h>
#include <sys/syscall.h>
#include <sys/prctl.h>
#include <linux/seccomp.h>
#include <linux/filter.h>
#include <pthread.h>
static inline uint64_t rd_ssbs(void){uint64_t v;__asm__ volatile("mrs %0, s3_3_c4_c2_6":"=r"(v));return (v>>12)&1;}
static inline uint64_t rd_dit(void){uint64_t v;__asm__ volatile("mrs %0, s3_3_c4_c2_5":"=r"(v));return (v>>24)&1;}
static inline void wr_ssbs(uint64_t b){uint64_t v=b<<12;__asm__ volatile("msr s3_3_c4_c2_6, %0"::"r"(v));}
static volatile int go=0; static volatile uint64_t peer_before=9, peer_after=9;
static void* peer(void*a){(void)a; wr_ssbs(1); peer_before=rd_ssbs(); while(!go){} syscall(SYS_getpid); peer_after=rd_ssbs(); return 0;}
int main(int argc,char**argv){
  unsigned flags = SECCOMP_FILTER_FLAG_TSYNC | (argc>1 ? SECCOMP_FILTER_FLAG_SPEC_ALLOW : 0);
  pthread_t t; pthread_create(&t,0,peer,0); usleep(20000);
  struct sock_filter f[] = { BPF_STMT(BPF_RET|BPF_K, SECCOMP_RET_ALLOW) };
  struct sock_fprog p = { 1, f };
  prctl(PR_SET_NO_NEW_PRIVS,1,0,0,0);
  printf("flags=0x%x spec_ctrl_before=0x%x\n", flags, prctl(PR_GET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS,0,0,0));
  wr_ssbs(1); uint64_t b=rd_ssbs(), db=rd_dit();
  long r = syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, flags, &p);
  uint64_t a=rd_ssbs(), da=rd_dit();
  printf("seccomp ret=%ld  caller SSBS %lu -> %lu (DIT %lu -> %lu)\n", r, b, a, db, da);
  wr_ssbs(1); printf("caller re-sets SSBS=1, readback=%lu; after getpid=", rd_ssbs()); syscall(SYS_getpid); printf("%lu\n", rd_ssbs());
  go=1; pthread_join(t,0);
  printf("peer thread SSBS before=%lu, after its next syscall=%lu\n", peer_before, peer_after);
  printf("spec_ctrl_after=0x%x\n", prctl(PR_GET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS,0,0,0));
  return 0;
}
