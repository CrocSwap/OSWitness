// D1558 m3: C3 MRS emulation, C4 sigframe/forced fault, C1 madvise (GB10)
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <sched.h>
#include <unistd.h>
#include <ucontext.h>
#include <sys/mman.h>
#include <sys/auxv.h>
#include <sys/wait.h>
#include <asm/sigcontext.h>
static unsigned long midr(void){ unsigned long v; asm volatile("mrs %0, midr_el1":"=r"(v)); return v; }
static unsigned long isar1(void){ unsigned long v; asm volatile("mrs %0, id_aa64isar1_el1":"=r"(v)); return v; }
static unsigned long mpidr(void){ unsigned long v; asm volatile("mrs %0, mpidr_el1":"=r"(v)); return v; }
static volatile unsigned long lr_seen, pc_seen; static char recs[256];
static void hnd(int s, siginfo_t *si, void *uc_){ ucontext_t *uc=uc_; struct sigcontext *m=(void*)&uc->uc_mcontext;
  lr_seen=m->regs[30]; pc_seen=m->pc; char *p=(char*)m->__reserved; int off=0; recs[0]=0;
  for(;;){ struct _aarch64_ctx *c=(void*)(p+off); off+=snprintf(recs+strlen(recs),0,"")*0; char t[64];
    snprintf(t,64,"%#x/%u ",c->magic,c->size); strcat(recs,t); if(!c->magic||!c->size) break; p+=c->size; }
  m->pc+=4; }
int main(void){
  for(int cpu=0; cpu<20; cpu++){ cpu_set_t s; CPU_ZERO(&s); CPU_SET(cpu,&s); if(sched_setaffinity(0,sizeof s,&s)) continue;
    printf("cpu %d midr %#lx isar1 %#lx mpidr %#lx\n", cpu, midr(), isar1(), mpidr()); }
  printf("hwcap_cpuid %d\n", !!(getauxval(AT_HWCAP)&(1<<11)));
  struct sigaction sa={0}; sa.sa_sigaction=hnd; sa.sa_flags=SA_SIGINFO; sigaction(SIGSEGV,&sa,0);
  char *g=mmap(0,4096,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); asm volatile("ldr x0,[%0]"::"r"(g):"x0");
  printf("sigframe_records %s\nhandler_lr %#lx vdso %#lx (lr-vdso %#lx)\n", recs, lr_seen, getauxval(AT_SYSINFO_EHDR), lr_seen-getauxval(AT_SYSINFO_EHDR));
  pid_t c=fork(); if(!c){ sigset_t all; sigfillset(&all); sigprocmask(SIG_SETMASK,&all,0); *(volatile char*)g=1; _exit(0);} int st; waitpid(c,&st,0);
  printf("forced_fault_blocked signaled %d sig %d\n", WIFSIGNALED(st), WTERMSIG(st));
  c=fork(); if(!c){ signal(SIGSEGV,SIG_IGN); *(volatile char*)g=1; _exit(0);} waitpid(c,&st,0);
  printf("forced_fault_ignored signaled %d sig %d\n", WIFSIGNALED(st), WTERMSIG(st));
  char *a=mmap(0,4096,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); a[0]=7; madvise(a,4096,MADV_DONTNEED); printf("dontneed_reads %d\n", a[0]);
  a[0]=7; madvise(a,4096,MADV_FREE); printf("free_reads_immediately %d\n", a[0]); a[1]=5; printf("free_after_write a0 %d a1 %d\n", a[0], a[1]);
  return 0; }
