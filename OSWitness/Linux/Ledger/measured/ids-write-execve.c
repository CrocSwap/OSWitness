/* SPDX-License-Identifier: Apache-2.0 */
// Measures single Linux calls against the rules, with the user's own rights: user and group ids, madvise, write, execve.
// gcc -O1 -Wall -Wextra -o m ids-write-execve.c && ./m     The output on a GB10 stands beside it. Exit code 0: all as the rules say.
// NOT measured: (1) an error from write although bytes are in the file, for example EIO with O_SYNC (needs a disk that fails);
// (2) a set of ids that really changes (needs rights); (3) the ids after a mapping is written in a new user namespace (refused there).
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <unistd.h>
#include <sched.h>
typedef unsigned long ul; typedef unsigned int ui;
static long sc(long n, ul a, ul b, ul c) { register long x8 asm("x8")=n; register ul x0 asm("x0")=a, x1 asm("x1")=b, x2 asm("x2")=c, x3 asm("x3")=0, x4 asm("x4")=0, x5 asm("x5")=0;
  asm volatile("svc 0":"+r"(x0):"r"(x8),"r"(x1),"r"(x2),"r"(x3),"r"(x4),"r"(x5):"memory","cc"); return (long)x0; }
static int bad; static void ck(const char*w, int ok, long got) { printf("%s %-70s %ld\n", ok?"ok ":"BAD", w, got); bad+=!ok; }
#define ALL 0xffffffffUL
static void h(int s) { (void)s; }
static int pend(int s) { sigset_t p; sigpending(&p); return sigismember(&p, s); }
static void child(const char *name, int (*f)(void)) { fflush(stdout); pid_t c=fork(); if (!c) { int r=f(); fflush(stdout); _exit(r); } int st; waitpid(c,&st,0);
  if (WIFSIGNALED(st)) ck(name, 0, -WTERMSIG(st)); else bad+=WEXITSTATUS(st); }
static int ids(void) { bad=0; ul u=getuid(), g=getgid(); ui r[3]={7,7,7}; long v;
  v=sc(174,0,0,0); ck("getuid: the whole register is the id", v==(long)u, v);
  v=sc(148,(ul)&r[0],(ul)&r[1],(ul)&r[2]); ck("getresuid: 0, three ids written", v==0&&r[0]==u&&r[1]==u&&r[2]==u, v);
  r[0]=7; v=sc(148,(ul)&r[0],8,(ul)&r[2]); ck("getresuid, second address bad: EFAULT", v==-EFAULT, v); ck("  the first id is written all the same", r[0]==u, r[0]);
  v=sc(146,u|(1UL<<32),0,0); ck("setuid(own id, upper bits set): 0, reads 32 bits", v==0, v);
  v=sc(146,ALL,0,0); ck("setuid(-1): EINVAL", v==-EINVAL, v); v=sc(146,0,0,0); ck("setuid(0) without rights: EPERM", v==-EPERM, v);
  v=sc(147,u,u,u); ck("setresuid(own three times): 0", v==0, v); v=sc(147,ALL,ALL,ALL); ck("setresuid(-1,-1,-1): 0", v==0, v);
  v=sc(147,ALL,0,ALL); ck("setresuid(-1,0,-1): EPERM", v==-EPERM, v); v=sc(145,u,ALL,0); ck("setreuid(own,-1): 0", v==0, v);
  v=sc(149,g,ALL,g); ck("setresgid(own,-1,own): 0", v==0, v);
  v=sc(148,(ul)&r[0],(ul)&r[1],(ul)&r[2]); ck("the user ids are as before", v==0&&r[0]==u&&r[1]==u&&r[2]==u, v);
  v=sc(151,0,0,0); ck("setfsuid(0): gives the old id, no error", v==(long)u, v); v=sc(151,ALL,0,0); ck("setfsuid(-1): still the old id", v==(long)u, v);
  v=prctl(PR_GET_DUMPABLE); ck("dumpable after all that (1 = kept)", v==0||v==1, v);
  ui l[64]; long n=sc(158,0,0,0); ck("getgroups(0): the number", n>=0&&n<=64, n); memset(l,7,sizeof l); v=sc(158,64,(ul)l,0); ck("getgroups(64): the same number", v==n, v);
  ck("  nothing written behind the list", l[n]==0x07070707u, l[n]); if (n>1) { v=sc(158,1,(ul)l,0); ck("getgroups(1) with more groups: EINVAL", v==-EINVAL, v); }
  v=sc(158,ALL,(ul)l,0); ck("getgroups(-1): EINVAL", v==-EINVAL, v); if (n) { v=sc(158,64,8,0); ck("getgroups, bad address: EFAULT", v==-EFAULT, v); }
  v=sc(159,0,0,0); ck("setgroups without rights: EPERM", v==-EPERM, v); return bad; }
static int same(ui *x) { ui y[7]; sc(148,(ul)&y[0],(ul)&y[1],(ul)&y[2]); sc(150,(ul)&y[3],(ul)&y[4],(ul)&y[5]); y[6]=(ui)sc(158,0,0,0); int s=!memcmp(x,y,sizeof y); memcpy(x,y,sizeof y); return s; }
static int sets(void) { bad=0; ul u=getuid(), g=getgid(); ui x[7]={0}; same(x);
  const struct { const char *w; long n; ul a,b,c; long want; } t[]={ // ids after each call: as before, also after a success, because it asks for the own ids
    {"setuid(own): 0",146,u,0,0,0}, {"setuid(0): EPERM",146,0,0,0,-EPERM}, {"setuid(-1): EINVAL",146,ALL,0,0,-EINVAL},
    {"setgid(own): 0",144,g,0,0,0}, {"setgid(0): EPERM",144,0,0,0,-EPERM}, {"setgid(-1): EINVAL",144,ALL,0,0,-EINVAL},
    {"setreuid(own,own): 0",145,u,u,0,0}, {"setreuid(-1,0): EPERM",145,ALL,0,0,-EPERM}, {"setregid(own,own): 0",143,g,g,0,0}, {"setregid(0,-1): EPERM",143,0,ALL,0,-EPERM},
    {"setresuid(own three times): 0",147,u,u,u,0}, {"setresuid(own,own,0): EPERM",147,u,u,0,-EPERM},
    {"setresgid(own three times): 0",149,g,g,g,0}, {"setresgid(0,own,own): EPERM",149,0,g,g,-EPERM}, {"setgroups(0): EPERM",159,0,0,0,-EPERM} };
  for (ul k=0;k<sizeof t/sizeof *t;k++) { char w[80]; long v=sc(t[k].n,t[k].a,t[k].b,t[k].c); snprintf(w,sizeof w,"%s, all ids as before",t[k].w); int s=same(x); ck(w, v==t[k].want&&s, v); } return bad; }
static int ns(void) { bad=0; ul u=getuid(); long v=sc(97,CLONE_NEWUSER,0,0); if (v) { printf("--  unshare(CLONE_NEWUSER) is refused here: %ld, not measured\n", v); return 0; }
  v=sc(174,0,0,0); ck("new user namespace: getuid gives 65534", v==65534, v); int f=open("/proc/self/uid_map",O_WRONLY); char b[64]; int n=sprintf(b,"5 %lu 1",u);
  if (f<0||write(f,b,n)!=n) { printf("--  uid_map can't be written here: errno %d, not measured\n", errno); return bad; } v=sc(174,0,0,0); ck("  after the mapping is written: the mapped number", v==5, v); return bad; }
static int adv(void) { bad=0; char *p=mmap(0,4096,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); p[0]=5; long v=sc(233,(ul)p,4096,4UL|(1UL<<32)); ck("madvise(DONTNEED with an upper bit set): 0", v==0, v); ck("  the byte is 0 now", p[0]==0, p[0]);
  v=sc(233,(ul)p,4096,1UL<<33); ck("madvise(only an upper bit) = NORMAL: 0", v==0, v); v=sc(233,(ul)p,4096,9999); ck("madvise(9999): EINVAL", v==-EINVAL, v); return bad; }
static int wr(void) { bad=0; int p[2]; char b[65536]; memset(b,1,sizeof b); int n0,n1; long v; int f=open("/dev/full",O_WRONLY); v=sc(64,f,(ul)b,10); ck("write to /dev/full: ENOSPC", v==-ENOSPC, v);
  if (pipe(p)) { return 1; }
  fcntl(p[1],F_SETFL,O_NONBLOCK); while (write(p[1],b,sizeof b)>0); ioctl(p[0],FIONREAD,&n0); v=sc(64,p[1],(ul)b,10); ioctl(p[0],FIONREAD,&n1); ck("write to a full pipe: EAGAIN", v==-EAGAIN, v); ck("  no byte more in the pipe", n0==n1, n1-n0);
  fcntl(p[1],F_SETFL,0); struct sigaction a={.sa_handler=h}; sigaction(SIGALRM,&a,0); struct itimerval t={{0,0},{0,50000}}; setitimer(ITIMER_REAL,&t,0); v=sc(64,p[1],(ul)b,10); ioctl(p[0],FIONREAD,&n1);
  ck("write to a full pipe, handler without SA_RESTART: EINTR", v==-EINTR, v); ck("  no byte more in the pipe", n0==n1, n1-n0);
  char d[8192]; if (read(p[0],d,8192)!=8192) return 1; setitimer(ITIMER_REAL,&t,0); v=sc(64,p[1],(ul)b,65536); ioctl(p[0],FIONREAD,&n1); ck("the same with room for a part: a short count, no error", v>0&&v<65536, v); ck("  exactly the count is in the pipe", n1==n0-8192+v, n1-(n0-8192));
  sigset_t s; sigemptyset(&s); sigaddset(&s,SIGPIPE); sigprocmask(SIG_BLOCK,&s,0); close(p[0]); v=sc(64,p[1],(ul)b,10); ck("write without a reader: EPIPE", v==-EPIPE, v); ck("  SIGPIPE is pending", pend(SIGPIPE)==1, pend(SIGPIPE)); return bad; }
static int ex(void) { bad=0; if (mkdir("d",0700)&&errno!=EEXIST) return 1; int f=open("d/x",O_WRONLY|O_CREAT|O_TRUNC,0700); if (write(f,"no known format",15)!=15) return 1; close(f); int d=open("d",O_RDONLY);
  sigset_t s; sigemptyset(&s); sigaddset(&s,SIGIO); sigprocmask(SIG_BLOCK,&s,0); if (fcntl(d,F_NOTIFY,DN_ACCESS|DN_MULTISHOT)) { printf("--  F_NOTIFY: errno %d, not measured\n",errno); return 0; }
  char *a[]={"x",0}; ck("before: SIGIO isn't pending", pend(SIGIO)==0, pend(SIGIO)); long v=sc(221,(ul)"d/x",(ul)a,0); ck("execve of a file without a known format: ENOEXEC", v==-ENOEXEC, v); ck("  SIGIO is pending now", pend(SIGIO)==1, pend(SIGIO));
  v=sc(221,(ul)"d/none",(ul)a,0); ck("execve of a file that isn't there: ENOENT", v==-ENOENT, v); v=sc(221,8,(ul)a,0); ck("execve, bad address of the path: EFAULT", v==-EFAULT, v); return bad; }
static int ex0(void) { char *e[]={"MEAS=1",0}; long v=sc(221,(ul)"/proc/self/exe",0,(ul)e); ck("execve with argv = 0", 0, v); return 1; }
int main(int argc, char **argv, char **envp) {
  if (envp[0]&&!strcmp(envp[0],"MEAS=1")) { ck("execve with argv = 0: the new program gets one empty text", argc==1&&argv[0][0]==0&&!envp[1], argc); return bad; }
  setvbuf(stdout,0,_IOLBF,0); child("ids",ids); child("sets",sets); child("namespace",ns); child("madvise",adv); child("write",wr); child("execve",ex); child("execve, no arguments",ex0);
  printf("%s, %d bad\n", bad?"NOT AS EXPECTED":"all as expected", bad); return bad!=0; }
