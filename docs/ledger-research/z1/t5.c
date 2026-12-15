/* t5 (Z1): ASLR off. Single-step BOTH threads from the clone3 event to exit_group.
   rec {flags, pc-base, insn, x[Rn]|sp, x[Rm], x[Rt]}; flags bit63 = worker, bit0 = segment
   (worker: 1 after executing STLR at 0x13050c; main: 1 once at 0x1305a4, i.e. after its LDAR saw the flag). */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <unistd.h>
#include <signal.h>
#include <time.h>
#include <errno.h>
#include <fcntl.h>
#include <sys/ptrace.h>
#include <sys/wait.h>
#include <sys/uio.h>
#include <sys/personality.h>
#include <linux/elf.h>
struct regs { uint64_t x[31], sp, pc, pstate; };
static int memfd=-1;
static int getr(pid_t t, struct regs*r){ struct iovec io={r,sizeof *r}; return ptrace(PTRACE_GETREGSET,t,NT_PRSTATUS,&io); }
static uint32_t rd32(uint64_t a){ uint32_t w=0xffffffff; pread(memfd,&w,4,(off_t)a); return w; }
static int memop(uint32_t i){ if(((i>>25)&5)==4) return 1; if((i&0xffffffe0)==0xd50b7420) return 2; if(((i>>25)&0xf)==2 && (i>>31)==1) return 3; return 0; }
int main(int c, char**v){
  int lim=atoi(v[1]); pid_t ch=fork();
  if(!ch){ personality(ADDR_NO_RANDOMIZE); int n=open("/dev/null",O_RDONLY); dup2(n,0); ptrace(PTRACE_TRACEME,0,0,0); char*e[]={0}; char*a[]={v[2],0}; raise(SIGSTOP); execve(v[2],a,e); _exit(99);}
  int st; waitpid(ch,&st,0);
  ptrace(PTRACE_SETOPTIONS,ch,0,PTRACE_O_TRACECLONE|PTRACE_O_TRACEEXEC|PTRACE_O_EXITKILL);
  ptrace(PTRACE_CONT,ch,0,0);
  FILE*f=fopen("trace5.bin","w"); uint64_t base=0; pid_t W=0; int on=0, segW=0, segM=0; long s[2]={0},m[2]={0},sve=0; time_t t0=time(0);
  for(;;){ pid_t t=waitpid(-1,&st,__WALL); if(t<0) break;
    if(WIFEXITED(st)||WIFSIGNALED(st)){ fprintf(stderr,"tid %d exit st=%x\n",t,st); continue; }
    if(time(0)-t0>lim){ fprintf(stderr,"TIMEOUT\n"); kill(ch,SIGKILL); break; }
    int sig=WSTOPSIG(st), ev=st>>16;
    if(ev==PTRACE_EVENT_EXEC){ char p[64],l[512]; sprintf(p,"/proc/%d/maps",ch); FILE*mp=fopen(p,"r"); fgets(l,sizeof l,mp); base=strtoull(l,0,16);
      FILE*o=fopen("maps5.txt","w"); fputs(l,o); while(fgets(l,sizeof l,mp)) fputs(l,o); fclose(o); fclose(mp);
      sprintf(p,"/proc/%d/mem",ch); memfd=open(p,O_RDONLY); fprintf(stderr,"base %lx\n",(unsigned long)base); ptrace(PTRACE_CONT,t,0,0); continue; }
    if(ev==PTRACE_EVENT_CLONE){ unsigned long n2; ptrace(PTRACE_GETEVENTMSG,t,0,&n2); W=(pid_t)n2; on=1; fprintf(stderr,"clone %d -> %d; stepping both\n",t,W); ptrace(PTRACE_SINGLESTEP,t,0,0); continue; }
    int sv=(sig==SIGTRAP||sig==SIGSTOP)?0:sig;
    if(on && (t==W||t==ch)){ struct regs r; getr(t,&r); uint32_t i=rd32(r.pc); int k=memop(i); int w=(t==W); uint64_t off=r.pc-base;
      if(!w && off==0x1305a4 && !segM){ segM=1; fprintf(stderr,"main past LDAR at main step %ld\n",s[0]); }
      s[w]++;
      if(k){ uint32_t rn=(i>>5)&31, rm=(i>>16)&31, rt=i&31; uint64_t rec[5];
        rec[0]=((uint64_t)w<<63)|(off<<8)|(uint64_t)(w?segW:segM); rec[1]=i; rec[2]=(rn==31)?r.sp:r.x[rn]; rec[3]=(rm==31)?0:r.x[rm]; rec[4]=(rt==31)?0:r.x[rt];
        fwrite(rec,8,5,f); m[w]++; if(k==3) sve++; }
      if(w && off==0x13050c){ segW=1; fprintf(stderr,"worker STLR at worker step %ld\n",s[1]); }
      if(w && i==0xd4000001 && r.x[8]==22) fprintf(stderr,"worker enters epoll_pwait at step %ld\n",s[1]);
      if(!w && i==0xd4000001 && r.x[8]==94) fprintf(stderr,"main exit_group at step %ld\n",s[0]);
      ptrace(PTRACE_SINGLESTEP,t,0,(void*)(long)sv); continue; }
    ptrace(PTRACE_CONT,t,0,(void*)(long)sv);
  }
  fclose(f); fprintf(stderr,"main steps %ld memops %ld | worker steps %ld memops %ld | sve %ld | secs %ld\n",s[0],m[0],s[1],m[1],sve,(long)(time(0)-t0));
}
