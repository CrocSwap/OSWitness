// B4 (sve-c-37a3): arm64 rt_sigframe layout on GB10, pinned kernel. Offsets from uapi headers and a live SIGSEGV frame.
#define _GNU_SOURCE
#include <stdio.h>
#include <stddef.h>
#include <signal.h>
#include <string.h>
#include <stdint.h>
#include <sys/mman.h>
#include <sys/auxv.h>
#include <ucontext.h>
#include <asm/sigcontext.h>
static volatile uint64_t g_sp, g_x29, g_x30, g_x1, g_x2, g_pstate;
static unsigned char dump[8192];
static uintptr_t g_frame;
static void h(int sig, siginfo_t *si, void *ucv){
  uint64_t sp, x29, x30; asm volatile("mov %0, sp":"=r"(sp)); asm volatile("mov %0, x29":"=r"(x29)); asm volatile("mov %0, x30":"=r"(x30));
  ucontext_t *uc = ucv; g_x1=(uint64_t)si; g_x2=(uint64_t)uc; g_frame=(uintptr_t)si;
  memcpy(dump, (void*)si, sizeof dump);
  uc->uc_mcontext.pc += 4;
}
int main(){
  printf("sizeof siginfo %zu ucontext(kernel) uc_mcontext off %zu sigcontext __reserved off %zu\n", sizeof(siginfo_t), offsetof(ucontext_t, uc_mcontext), offsetof(struct sigcontext, __reserved));
  printf("uc_sigmask off %zu uc_stack off %zu fpsimd_context %zu esr_context %zu sve_context %zu\n", offsetof(ucontext_t, uc_sigmask), offsetof(ucontext_t, uc_stack), sizeof(struct fpsimd_context), sizeof(struct esr_context), sizeof(struct sve_context));
  struct sigaction sa; memset(&sa,0,sizeof sa); sa.sa_sigaction=h; sa.sa_flags=SA_SIGINFO; sigaction(SIGSEGV,&sa,0);
  char *g = mmap(0,4096,PROT_NONE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
  uint64_t spb; asm volatile("mov %0, sp":"=r"(spb));
  asm volatile("ldr x0,[%0]"::"r"(g):"x0","memory");
  printf("sp_before %#lx frame(si) %#lx uc-si %ld\n", spb, (unsigned long)g_frame, (long)(g_x2-g_x1));
  ucontext_t *uc = (ucontext_t*)(dump + (g_x2-g_x1));
  printf("mc.sp %#llx (== sp_before? %d) fault_address %#llx pstate %#llx\n", uc->uc_mcontext.sp, uc->uc_mcontext.sp==spb, uc->uc_mcontext.fault_address, uc->uc_mcontext.pstate);
  printf("sp_before - frame = %ld\n", (long)(spb - g_frame));
  unsigned char *r = (unsigned char*)uc->uc_mcontext.__reserved; size_t off = r - dump;
  for(;;){ uint32_t m,s; memcpy(&m,r,4); memcpy(&s,r+4,4); printf("record @frame+%zu magic %#x size %u", off, m, s);
    if(m==0x53564501){ uint16_t vl,fl; memcpy(&vl,r+8,2); memcpy(&fl,r+10,2); printf(" vl %u flags %u", vl, fl);} 
    if(m==0x45535201){ uint64_t e; memcpy(&e,r+8,8); printf(" esr %#lx", e);} 
    printf("\n"); if(!m) break; r+=s; off+=s; }
  printf("uc_flags %lu uc_link %p ss_flags %d\n", uc->uc_flags, uc->uc_link, uc->uc_stack.ss_flags);
  printf("vdso %#lx\n", getauxval(AT_SYSINFO_EHDR));
  return 0;
}
