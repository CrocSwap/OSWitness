/* SPDX-License-Identifier: Apache-2.0 */
// Measures single Linux calls against the rules, with the user's own rights: clone, clone3, wait, exit, futex and seccomp.
// gcc -O1 -Wall -Wextra -o m life.c && ./m     Run it in an empty folder. The output on a GB10 stands beside it.
// Exit code 0: all as the rules say. "--": not measured. An agreement here is no proof that a rule is complete.
// Group 5: ExitTid.lean, Wait.lean, Clone.lean, FutexDefs.lean,
// Exit.lean, Prctl.lean seccompRow. No non-owned targets, namespaces,
// register-state probes or non-last-thread exits.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <linux/filter.h>
#include <linux/futex.h>
#include <linux/sched.h>
#include <linux/seccomp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef unsigned long ul;
#define PTR(p) ((ul)(uintptr_t)(p))
#define HI (1UL<<32)
#ifndef P_PIDFD
#define P_PIDFD 3
#endif
#ifndef CLONE_PIDFD
#define CLONE_PIDFD 0x00001000
#endif
#ifndef FUTEX_LOCK_PI2
#define FUTEX_LOCK_PI2 13
#endif
static int bad;
static int clone_available;

static long raw(long n,ul a,ul b,ul c,ul d,ul e,ul f) {
    register long x8 asm("x8")=n;
    register ul x0 asm("x0")=a,x1 asm("x1")=b,x2 asm("x2")=c;
    register ul x3 asm("x3")=d,x4 asm("x4")=e,x5 asm("x5")=f;
    asm volatile("svc 0":"+r"(x0):
                 "r"(x8),"r"(x1),"r"(x2),"r"(x3),"r"(x4),"r"(x5):
                 "memory","cc");
    return (long)x0;
}
static void ck(const char *label,int ok,long got) {
    printf("%s %-73s %ld\n",ok?"ok ":"BAD",label,got);
    bad+=!ok;
}
static void skip(const char *label,const char *why,long v) {
    printf("--  %-73s %s (%ld)\n",label,why,v);
}
static void noop(int s) { (void)s; }
static int pending(int s) {
    sigset_t p; sigemptyset(&p);
    return sigpending(&p)==0?sigismember(&p,s):-1;
}
static int wait_owned(pid_t p,int *status) {
    pid_t n;
    do { n=waitpid(p,status,__WALL); } while(n<0&&errno==EINTR);
    return n==p;
}
static void reap_if_owned(pid_t p) {
    int st;
    if(p>0) {
        if(!wait_owned(p,&st)&&errno!=ECHILD) skip("child cleanup","wait failed",-errno);
    }
}
static void raw_exit(int group,ul status) {
    raw(group?SYS_exit_group:SYS_exit,status,0,0,0,0,0);
    _exit(127);
}
static void child(const char *label,void (*fn)(void)) {
    fflush(stdout);
    pid_t p=fork();
    if(p<0) { skip(label,"fork refused",-errno); return; }
    if(!p) {
        bad=0;
        sigset_t s; sigemptyset(&s); sigaddset(&s,SIGALRM);
        sigprocmask(SIG_UNBLOCK,&s,NULL);
        alarm(4);
        fn();
        fflush(stdout);
        _exit(bad>125?125:bad);
    }
    int st;
    if(!wait_owned(p,&st)) { ck(label,0,-errno); return; }
    if(WIFEXITED(st)) bad+=WEXITSTATUS(st);
    else ck(label,0,st);
}

struct guarded {
    _Alignas(16) unsigned char b[16+160+16];
};
static void reset(struct guarded *g) { memset(g->b,0xa5,sizeof(g->b)); }
static ul ptr(struct guarded *g) { return PTR(g->b+16); }
static int filled(const unsigned char *p,size_t n) {
    for(size_t i=0;i<n;i++) if(p[i]!=0xa5) return 0;
    return 1;
}
static void frame(const char *label,struct guarded *g,size_t n) {
    ck(label,n<=160&&filled(g->b,16)&&filled(g->b+16+n,sizeof(g->b)-16-n),0);
}
static uint32_t word(const struct guarded *g) {
    uint32_t v; memcpy(&v,g->b+16,4); return v;
}
static int syncbyte(int fd,int send_it) {
    unsigned char b=0x71; ssize_t n;
    do { n=send_it?write(fd,&b,1):read(fd,&b,1); } while(n<0&&errno==EINTR);
    return n==1;
}

// ExitTid.lean setTidAddressRow / setRobustListRow: valid size exactly 24;
// success updates kernel pointer, writes no user memory.
static struct robust_list_head robust;
static void tid_and_robust(void) {
    struct guarded g;
    reset(&g);
    long v=raw(SYS_set_tid_address,ptr(&g),0,0,0,0,0);
    ck("set_tid_address own tid return",v==getpid(),v);
    frame("set_tid_address writes no memory",&g,0);
    v=raw(SYS_set_tid_address,0,0,0,0,0,0);
    ck("set_tid_address NULL returns own tid",v==getpid(),v);
    _Static_assert(sizeof(robust)==24,"robust head ABI");
    robust.list.next=&robust.list;
    robust.futex_offset=8;
    robust.list_op_pending=NULL;
    struct robust_list_head copy=robust;
    int before=pending(SIGIO);
    v=raw(SYS_set_robust_list,PTR(&robust),24,0,0,0,0);
    ck("set_robust_list 24: 0",v==0,v);
    ck("set_robust_list head unchanged",!memcmp(&robust,&copy,24),0);
    int after=pending(SIGIO);
    ck("set_robust_list SIGIO unchanged",before>=0&&after==before,after);
    reset(&g);
    v=raw(SYS_set_robust_list,ptr(&g),24|HI,0,0,0,0);
    ck("set_robust_list len 24|HI: EINVAL",v==-EINVAL,v);
    frame("set_robust_list high len no writes",&g,0);
    v=raw(SYS_set_robust_list,ptr(&g),23,0,0,0,0);
    ck("set_robust_list len 23: EINVAL",v==-EINVAL,v);
    frame("set_robust_list short len no writes",&g,0);
    v=raw(SYS_set_robust_list,0,24,0,0,0,0);
    ck("set_robust_list NULL head len 24: 0",v==0,v);
    // Leave a valid empty list until child exit.
    raw(SYS_set_robust_list,PTR(&robust),24,0,0,0,0);
}

static long w4(ul pid,ul status,ul options,ul ru) {
    return raw(SYS_wait4,pid,status,options,ru,0,0);
}
static long wi(ul which,ul id,ul info,ul options,ul ru) {
    return raw(SYS_waitid,which,id,info,options,ru,0);
}
static pid_t exit_child(int group,ul status) {
    fflush(stdout);
    pid_t p=fork();
    if(p==0) raw_exit(group,status);
    if(p<0) skip("exit child","fork refused",-errno);
    return p;
}
// Child waits for pipe EOF/byte, bounded by alarm.
static pid_t waiting_child(int *gate) {
    int f[2];
    if(pipe(f)<0) { skip("wait child","pipe refused",-errno); return -1; }
    fflush(stdout);
    pid_t p=fork();
    if(!p) {
        alarm(2);
        close(f[1]);
        (void)syncbyte(f[0],0);
        close(f[0]);
        raw_exit(1,0x39);
    }
    close(f[0]);
    if(p<0) { close(f[1]); skip("wait child","fork refused",-errno); return -1; }
    *gate=f[1]; return p;
}

static void waits(void) {
    struct guarded st,ru,si;
    long v;
    // Wait.lean wait4Row: no children => ECHILD, no output on ordinary error.
    reset(&st); reset(&ru);
    v=w4((ul)-1,ptr(&st),WNOHANG,ptr(&ru));
    ck("wait4 no children: ECHILD",v==-ECHILD,v);
    frame("wait4 ECHILD status unchanged",&st,0);
    frame("wait4 ECHILD rusage unchanged",&ru,0);
    v=w4((ul)(long)INT_MIN,0,0,0);
    ck("wait4 INT_MIN: ESRCH",v==-ESRCH,v);
    v=w4((ul)-1,0,0x100000,0);
    ck("wait4 invalid options: EINVAL",v==-EINVAL,v);

    // Wait.lean waitidRow: error may write infop, not rusage.
    reset(&si); reset(&ru);
    v=wi(P_ALL,0,ptr(&si),WEXITED|WNOHANG,ptr(&ru));
    ck("waitid no child: ECHILD",v==-ECHILD,v);
    frame("waitid ECHILD siginfo frame",&si,128);
    frame("waitid ECHILD rusage unchanged",&ru,0);
    reset(&si);
    v=wi(99,0,ptr(&si),WEXITED,0);
    ck("waitid invalid which: EINVAL",v==-EINVAL,v);
    frame("waitid invalid which siginfo frame",&si,128);
    v=wi(P_ALL,0,0,WNOHANG,0);
    ck("waitid missing event options: EINVAL",v==-EINVAL,v);
    v=wi(P_ALL,0,0,WEXITED|0x100000,0);
    ck("waitid invalid options: EINVAL",v==-EINVAL,v);
    v=wi(P_PIDFD,INT_MAX,0,WEXITED|WNOHANG,0);
    ck("waitid invalid pidfd: EBADF",v==-EBADF,v);

    // Exit.lean exitRow/exitGroupRow: low eight bits of status, terminal.
    // Wait.lean wait4Row: child PID, status 4, usage 144, reaps.
    for(int group=0;group<2;group++) {
        pid_t p=exit_child(group,0x123|HI);
        if(p<0) continue;
        reset(&st); reset(&ru);
        v=w4((ul)p|HI,ptr(&st),HI,ptr(&ru));
        ck(group?"wait4 exit_group child pid|HI: pid":"wait4 exit child pid|HI: pid",v==p,v);
        frame("wait4 status 4-byte frame",&st,4);
        frame("wait4 rusage 144-byte frame",&ru,144);
        int s=(int)word(&st);
        ck(group?"exit_group status low 8 bits":"exit status low 8 bits",
           WIFEXITED(s)&&WEXITSTATUS(s)==0x23,WIFEXITED(s)?WEXITSTATUS(s):-1);
        if(v!=p) reap_if_owned(p);
        v=w4((ul)p,0,WNOHANG,0);
        ck("wait4 reaped child: ECHILD",v==-ECHILD,v);
    }

    int gate=-1;
    pid_t p=waiting_child(&gate);
    if(p>0) {
        reset(&st); reset(&ru);
        // WaitShape permits zero with child still registered.
        v=w4((ul)p,ptr(&st),WNOHANG|HI,ptr(&ru));
        ck("wait4 living child WNOHANG|HI: 0",v==0,v);
        frame("wait4 nohang status unchanged",&st,0);
        frame("wait4 nohang usage unchanged",&ru,0);
        reset(&si); reset(&ru);
        v=wi(P_PID|HI,(ul)p|HI,ptr(&si),WEXITED|WNOHANG|HI,ptr(&ru));
        ck("waitid living child high args, WNOHANG: 0",v==0,v);
        frame("waitid nohang siginfo frame",&si,128);
        frame("waitid nohang usage frame",&ru,144);
        siginfo_t info;
        memcpy(&info,si.b+16,sizeof(info));
        ck("waitid no event pid zero",info.si_pid==0,info.si_pid);
        // WaitShape restartSys; RestartDefs.lean returns EINTR after
        // a handled interruption without SA_RESTART.
        struct sigaction sa={.sa_handler=noop};
        sigemptyset(&sa.sa_mask);
        struct itimerval it={{0,20000},{0,20000}}, stop={{0,0},{0,0}};
        int armed=sigaction(SIGALRM,&sa,NULL)==0;
        if(armed&&setitimer(ITIMER_REAL,&it,NULL)==0) {
            reset(&st); reset(&ru);
            v=w4((ul)p,ptr(&st),0,ptr(&ru));
            setitimer(ITIMER_REAL,&stop,NULL);
            ck("wait4 interrupted restartSys user return EINTR",v==-EINTR,v);
            frame("wait4 interrupted status unchanged",&st,0);
            frame("wait4 interrupted rusage unchanged",&ru,0);
        } else skip("wait4 restart","timer setup refused",-errno);
        // WaitShape restartSys permits waitid to write its siginfo, not usage.
        if(armed&&setitimer(ITIMER_REAL,&it,NULL)==0) {
            reset(&si); reset(&ru);
            v=wi(P_PID,(ul)p,ptr(&si),WEXITED,ptr(&ru));
            setitimer(ITIMER_REAL,&stop,NULL);
            ck("waitid interrupted restartSys user return EINTR",v==-EINTR,v);
            frame("waitid interrupted siginfo frame",&si,128);
            frame("waitid interrupted usage unchanged",&ru,0);
        } else skip("waitid restart","timer setup refused",-errno);
        close(gate);
        reap_if_owned(p);
    }

    sigset_t chld;
    sigemptyset(&chld); sigaddset(&chld,SIGCHLD);
    int blocked_chld=sigprocmask(SIG_BLOCK,&chld,NULL)==0;
    p=exit_child(1,0x57);
    if(p>0) {
        // Wait.lean waitidRow: WNOWAIT, reaping, both buffers.
        reset(&si); reset(&ru);
        v=wi(P_PID,(ul)p,ptr(&si),WEXITED|WNOWAIT,ptr(&ru));
        ck("waitid WNOWAIT exited child: 0",v==0,v);
        frame("waitid siginfo 128-byte frame",&si,128);
        frame("waitid rusage 144-byte frame",&ru,144);
        siginfo_t info;
        memcpy(&info,si.b+16,sizeof(info));
        ck("waitid exit info child/status",
           info.si_pid==p&&info.si_code==CLD_EXITED&&info.si_status==0x57,info.si_status);
        int prior_chld=pending(SIGCHLD);
        reset(&si);
        v=wi(P_PID,(ul)p,ptr(&si),WEXITED,0);
        ck("waitid after WNOWAIT reaps: 0",v==0,v);
        frame("waitid reap siginfo frame",&si,128);
        if(blocked_chld) {
            int after=pending(SIGCHLD);
            ck("waitid reap leaves pending SIGCHLD unchanged",prior_chld==1&&after==prior_chld,after);
        } else skip("waitid pending SIGCHLD","mask setup failed",0);
        if(v!=0) reap_if_owned(p);
        v=wi(P_PID,(ul)p,0,WEXITED|WNOHANG,0);
        ck("waitid reaped child: ECHILD",v==-ECHILD,v);
    }

    // WaitShape EFAULT allows reaping before copy-out failure.
    p=exit_child(1,0x20);
    if(p>0) {
        reset(&ru);
        v=w4((ul)p,8,0,ptr(&ru));
        ck("wait4 bad status: EFAULT",v==-EFAULT,v);
        frame("wait4 EFAULT usage frame",&ru,144);
        v=w4((ul)p,0,WNOHANG,0);
        ck("wait4 EFAULT child already reaped",v==-ECHILD,v);
        if(v!=p&&v!=-ECHILD) reap_if_owned(p);
    }
    p=exit_child(1,0x20);
    if(p>0) {
        reset(&ru);
        v=wi(P_PID,(ul)p,8,WEXITED,ptr(&ru));
        ck("waitid bad siginfo: EFAULT",v==-EFAULT,v);
        frame("waitid EFAULT usage frame",&ru,144);
        v=wi(P_PID,(ul)p,0,WEXITED|WNOHANG,0);
        ck("waitid EFAULT child already reaped",v==-ECHILD,v);
        if(v!=0&&v!=-ECHILD) reap_if_owned(p);
    }
}

static long clone_raw(ul flags,ul parent_tid,ul child_tid) {
    // AArch64 clone argument order in Clone.lean.
    return raw(SYS_clone,flags,0,parent_tid,0,child_tid,0);
}
// Snapshot the lowest free slot immediately before creating a pidfd.
static int unused_fd(void) {
    int fd=dup(STDOUT_FILENO);
    if(fd>=0) close(fd);
    return fd;
}
static void clones(void) {
    struct guarded pt,ct;
    reset(&pt); reset(&ct);
    // Clone.lean cloneEffect: positive new PID, parent_tid 4-byte write;
    // CHILD_SETTID is written in the separate address space of the child.
    long v=clone_raw(SIGCHLD|CLONE_PARENT_SETTID|CLONE_CHILD_SETTID,ptr(&pt),ptr(&ct));
    if(v==0) {
        int ok=word(&ct)==(uint32_t)getpid()&&filled(ct.b,16)&&filled(ct.b+20,sizeof(ct.b)-20);
        raw_exit(1,ok?0:1);
    }
    if(v<0) {
        skip("clone valid process creation","refused",v); return;
    }
    clone_available=1;
    pid_t p=(pid_t)v;
    ck("clone process positive PID",v==p&&p>0&&p!=getpid(),v);
    ck("clone parent_tid equals child PID",word(&pt)==(uint32_t)p,word(&pt));
    frame("clone parent_tid 4-byte frame",&pt,4);
    frame("clone parent child_tid untouched",&ct,0);
    int st=0;
    int waited=wait_owned(p,&st);
    ck("clone child observation outside parent row, CHILD_SETTID",
       waited&&WIFEXITED(st)&&WEXITSTATUS(st)==0,st);

    // Clone.lean cloneErrnos EINVAL for old-clone PIDFD and PARENT_SETTID collision.
    reset(&pt);
    v=clone_raw(SIGCHLD|CLONE_PARENT_SETTID|CLONE_PIDFD,ptr(&pt),0);
    if(v==0) raw_exit(1,0);
    ck("clone PIDFD/PARENT_SETTID collision: EINVAL",v==-EINVAL,v);
    frame("clone EINVAL parent output frame",&pt,4);
    if(v>0) reap_if_owned((pid_t)v);

    // Clone.lean cloneErrnos EFAULT when pidfd output is inaccessible.
    v=clone_raw(SIGCHLD|CLONE_PIDFD,8,0);
    if(v==0) raw_exit(1,0);
    ck("clone PIDFD bad output: EFAULT",v==-EFAULT,v);
    if(v>0) reap_if_owned((pid_t)v);

    // Clone.lean cloneEffect: PIDFD allowed to install one descriptor.
    // Wait.lean waitidRow EAGAIN on nonblocking pidfd.
    int gate[2];
    if(pipe(gate)<0) { skip("clone PIDFD","pipe refused",-errno); return; }
    reset(&pt);
    int free_slot=unused_fd();
    v=clone_raw(SIGCHLD|CLONE_PIDFD,ptr(&pt),0);
    if(v==0) {
        alarm(2);
        close(gate[1]); (void)syncbyte(gate[0],0); close(gate[0]);
        raw_exit(1,0x43);
    }
    close(gate[0]);
    ck("clone PIDFD: success",v>0&&v<=INT_MAX&&v!=getpid(),v);
    frame("clone PIDFD 4-byte frame",&pt,4);
    if(v>0) {
        p=(pid_t)v;
        int pidfd=(int)word(&pt);
        int f=fcntl(pidfd,F_GETFD);
        ck("clone PIDFD installed descriptor",f>=0&&pidfd==free_slot,pidfd);
        if(f>=0&&pidfd==free_slot) {
            int flags=fcntl(pidfd,F_GETFL);
            if(flags>=0&&fcntl(pidfd,F_SETFL,flags|O_NONBLOCK)==0) {
                struct guarded si;
                reset(&si);
                long n=wi(P_PIDFD,(ul)pidfd,ptr(&si),WEXITED,0);
                ck("waitid nonblocking pidfd living child: EAGAIN",n==-EAGAIN,n);
                frame("waitid pidfd EAGAIN siginfo frame",&si,128);
            } else skip("waitid pidfd EAGAIN","nonblocking flag refused",-errno);
            if(flags>=0&&fcntl(pidfd,F_SETFL,flags)==0) {
                close(gate[1]); gate[1]=-1;
                struct guarded si;
                reset(&si);
                long n=wi(P_PIDFD,(ul)pidfd,ptr(&si),WEXITED|WNOWAIT,0);
                ck("waitid pidfd WNOWAIT exited child: 0",n==0,n);
                frame("waitid pidfd success siginfo frame",&si,128);
                siginfo_t info;
                memcpy(&info,si.b+16,sizeof(info));
                ck("waitid pidfd child/status",info.si_pid==p&&info.si_code==CLD_EXITED&&info.si_status==0x43,info.si_status);
            }
            close(pidfd);
        }
        if(gate[1]>=0) close(gate[1]);
        reap_if_owned(p);
    } else close(gate[1]);
}

// Clone.lean clone3Row: clone_args first 64 bytes, parent_tid and pidfd writes.
// The first valid attempt determines whether the environment permits clone3.
static void clones3(void) {
#ifdef SYS_clone3
    struct guarded pt,ct,pf;
    reset(&pt); reset(&ct); reset(&pf);
    struct clone_args a={0};
    a.flags=CLONE_PARENT_SETTID|CLONE_CHILD_SETTID|CLONE_PIDFD;
    a.parent_tid=ptr(&pt); a.child_tid=ptr(&ct); a.pidfd=ptr(&pf);
    a.exit_signal=SIGCHLD;
    int free_slot=unused_fd();
    long v=raw(SYS_clone3,PTR(&a),sizeof(a),0,0,0,0);
    if(v==0) {
        int ok=word(&ct)==(uint32_t)getpid()&&filled(ct.b,16)&&filled(ct.b+20,sizeof(ct.b)-20);
        raw_exit(1,ok?0:1);
    }
    if(v==-ENOSYS||v==-EPERM||v==-EACCES) {
        skip("clone3 valid call","refused",v); return;
    }
    ck("clone3 process success",v>0&&v<=INT_MAX&&v!=getpid(),v);
    if(v<=0) return;
    pid_t p=(pid_t)v;
    ck("clone3 parent_tid equals child PID",word(&pt)==(uint32_t)p,word(&pt));
    frame("clone3 parent_tid 4-byte frame",&pt,4);
    frame("clone3 pidfd 4-byte frame",&pf,4);
    frame("clone3 parent child_tid untouched",&ct,0);
    int pidfd=(int)word(&pf);
    int f=fcntl(pidfd,F_GETFD);
    ck("clone3 pidfd installed",f>=0&&pidfd==free_slot,pidfd);
    if(f>=0&&pidfd==free_slot) close(pidfd);
    int st=0;
    int waited=wait_owned(p,&st);
    ck("clone3 child observation outside parent row, CHILD_SETTID",waited&&WIFEXITED(st)&&WEXITSTATUS(st)==0,st);

    // Clone.lean clone3Row explicit E2BIG/EFAULT/EINVAL fallback.
    reset(&pt); reset(&pf);
    v=raw(SYS_clone3,PTR(&a),16,0,0,0,0);
    if(v==0) raw_exit(1,0);
    ck("clone3 short args: EINVAL",v==-EINVAL,v);
    frame("clone3 short args parent_tid frame",&pt,0);
    frame("clone3 short args pidfd frame",&pf,0);
    if(v>0) reap_if_owned((pid_t)v);
    v=raw(SYS_clone3,8,sizeof(a),0,0,0,0);
    if(v==0) raw_exit(1,0);
    ck("clone3 unreadable args: EFAULT",v==-EFAULT,v);
    if(v>0) reap_if_owned((pid_t)v);
    struct { struct clone_args args; uint64_t extra; } oversized={0};
    oversized.args.exit_signal=SIGCHLD;
    oversized.extra=1;
    v=raw(SYS_clone3,PTR(&oversized),sizeof(oversized),0,0,0,0);
    if(v==0) raw_exit(1,0);
    ck("clone3 nonzero extension: E2BIG",v==-E2BIG,v);
    if(v>0) reap_if_owned((pid_t)v);
    a.flags=CLONE_PIDFD;
    a.pidfd=8;
    v=raw(SYS_clone3,PTR(&a),sizeof(a),0,0,0,0);
    if(v==0) raw_exit(1,0);
    ck("clone3 bad pidfd output: EFAULT",v==-EFAULT,v);
    if(v>0) reap_if_owned((pid_t)v);
#else
    skip("clone3","syscall number missing in build headers",0);
#endif
}

static void clone_limits(void) {
    // Clone.lean cloneErrnos EAGAIN under own RLIMIT_NPROC.
    struct rlimit original,lim;
    if(getrlimit(RLIMIT_NPROC,&original)==0) {
        lim=original; lim.rlim_cur=0;
        if(setrlimit(RLIMIT_NPROC,&lim)==0) {
            long v=clone_raw(SIGCHLD,0,0);
            if(v==0) raw_exit(1,0);
            ck("clone own NPROC limit zero: EAGAIN",v==-EAGAIN,v);
            if(v>0) reap_if_owned((pid_t)v);
            if(setrlimit(RLIMIT_NPROC,&original)<0) {
                skip("clone limit restore","refused",-errno); return;
            }
        } else skip("clone EAGAIN","limit refused",-errno);
    }
    // Clone.lean cloneErrnos EMFILE when allocating a pidfd.
    if(getrlimit(RLIMIT_NOFILE,&original)!=0||original.rlim_cur<8) {
        skip("clone PIDFD EMFILE","limit unavailable",0); return;
    }
    lim=original; lim.rlim_cur=8;
    if(setrlimit(RLIMIT_NOFILE,&lim)<0) { skip("clone PIDFD EMFILE","limit refused",-errno); return; }
    int fds[8],n=0;
    while(n<8) {
        int f=dup(STDOUT_FILENO);
        if(f<0) break;
        fds[n++]=f;
    }
    if(n<8&&errno==EMFILE) {
        struct guarded g;
        reset(&g);
        long v=clone_raw(SIGCHLD|CLONE_PIDFD,ptr(&g),0);
        if(v==0) raw_exit(1,0);
        ck("clone PIDFD at NOFILE limit: EMFILE",v==-EMFILE,v);
        frame("clone EMFILE parent output frame",&g,4);
        if(v>0) reap_if_owned((pid_t)v);
    } else skip("clone PIDFD EMFILE","could not fill bounded table",n);
    while(n) close(fds[--n]);
}

static void clones_and_limits(void) {
    clones();
    if(clone_available) clone_limits();
}
static long fut(ul addr,ul op,ul val,ul arg4,ul addr2,ul val3) {
    // FutexDefs.lean all branches keep pending signals unchanged.
    int io=pending(SIGIO),pipe=pending(SIGPIPE);
    long v=raw(SYS_futex,addr,op,val,arg4,addr2,val3);
    ck("futex blocked SIGIO/SIGPIPE unchanged",io>=0&&pipe>=0&&pending(SIGIO)==io&&pending(SIGPIPE)==pipe,0);
    return v;
}
static void putword(struct guarded *g,uint32_t x) { reset(g); memcpy(g->b+16,&x,4); }

static void futex_basic(void) {
    struct guarded a,b;
    putword(&a,7); putword(&b,5);
    ul x=ptr(&a),y=ptr(&b);
    struct timespec zero={0,0}, short_wait={0,1000000}, invalid={0,1000000000};
    long v;
    // FutexDefs.lean WAIT: EAGAIN only if low 32-bit value differs; no writes.
    v=fut(x,FUTEX_WAIT|FUTEX_PRIVATE_FLAG|HI,6|HI,PTR(&zero),0,0);
    ck("futex WAIT op/val|HI mismatch: EAGAIN",v==-EAGAIN,v);
    frame("futex WAIT mismatch guard",&a,4);
    ck("futex WAIT mismatch word unchanged",word(&a)==7,word(&a));
    v=fut(x,FUTEX_WAIT|FUTEX_PRIVATE_FLAG|HI,7|HI,PTR(&short_wait),0,0);
    ck("futex WAIT matches low val, finite timeout: ETIMEDOUT",v==-ETIMEDOUT,v);
    frame("futex WAIT timeout guard",&a,4);
    ck("futex WAIT timeout word unchanged",word(&a)==7,word(&a));
    v=fut(x,FUTEX_WAIT|FUTEX_PRIVATE_FLAG,7,PTR(&invalid),0,0);
    ck("futex WAIT invalid timeout: EINVAL",v==-EINVAL,v);
    v=fut(x,FUTEX_WAIT|FUTEX_PRIVATE_FLAG,7,8,0,0);
    ck("futex WAIT bad timeout: EFAULT",v==-EFAULT,v);
    v=fut(8,FUTEX_WAIT|FUTEX_PRIVATE_FLAG,7,PTR(&zero),0,0);
    ck("futex WAIT bad word: EFAULT",v==-EFAULT,v);
    v=fut(x+1,FUTEX_WAIT|FUTEX_PRIVATE_FLAG,7,PTR(&zero),0,0);
    ck("futex WAIT unaligned: EINVAL",v==-EINVAL,v);
    // FutexDefs.lean cmd=9 WAIT_BITSET also quiet; absolute elapsed timeout.
    v=fut(x,FUTEX_WAIT_BITSET|FUTEX_PRIVATE_FLAG|FUTEX_CLOCK_REALTIME,7,PTR(&zero),0,FUTEX_BITSET_MATCH_ANY);
    ck("futex WAIT_BITSET realtime expired: ETIMEDOUT",v==-ETIMEDOUT,v);
    v=fut(x,FUTEX_WAIT_BITSET|FUTEX_PRIVATE_FLAG,7,PTR(&zero),0,0);
    ck("futex WAIT_BITSET zero bitset: EINVAL",v==-EINVAL,v);
    frame("futex waits leave guarded word frame",&a,4);
    ck("futex waits leave word unchanged",word(&a)==7,word(&a));

    // FutexDefs.lean non-dispatched => ENOSYS (timed invalid copy may differ).
    v=fut(x,127,7,0,0,0);
    ck("futex unknown command: ENOSYS",v==-ENOSYS,v);
    v=fut(x,FUTEX_FD,7,0,0,0);
    ck("futex removed FD command: ENOSYS",v==-ENOSYS,v);
    v=fut(x,FUTEX_WAKE|FUTEX_CLOCK_REALTIME,1,0,0,0);
    ck("futex WAKE realtime flag: ENOSYS",v==-ENOSYS,v);
    v=fut(x,FUTEX_WAIT|FUTEX_CLOCK_REALTIME,7,PTR(&zero),0,0);
    ck("futex WAIT realtime flag (non-dispatched): ENOSYS",v==-ENOSYS,v);
    v=fut(x,FUTEX_WAIT|FUTEX_CLOCK_REALTIME,7,8,0,0);
    ck("futex WAIT unsupported clock and bad timeout: EFAULT",v==-EFAULT,v);

    // FutexDefs.lean WAKE/WAKE_BITSET: bounded return, no word writes.
    v=fut(x,FUTEX_WAKE|FUTEX_PRIVATE_FLAG|HI,1|HI,0,0,0);
    ck("futex WAKE no waiters with op/val|HI: 0",v==0,v);
    v=fut(x,FUTEX_WAKE_BITSET|FUTEX_PRIVATE_FLAG,1,0,0,FUTEX_BITSET_MATCH_ANY);
    ck("futex WAKE_BITSET no waiters: 0",v==0,v);
    v=fut(x,FUTEX_WAKE_BITSET|FUTEX_PRIVATE_FLAG,1,0,0,0);
    ck("futex WAKE_BITSET zero bitset: EINVAL",v==-EINVAL,v);
    v=fut(x+1,FUTEX_WAKE|FUTEX_PRIVATE_FLAG,1,0,0,0);
    ck("futex WAKE unaligned: EINVAL",v==-EINVAL,v);
    // Shared (no PRIVATE) forces a key lookup for the inaccessible address.
    v=fut(8,FUTEX_WAKE,1,0,0,0);
    ck("futex WAKE bad shared word: EFAULT",v==-EFAULT,v);
    frame("futex WAKE guard",&a,4);
    ck("futex WAKE word unchanged",word(&a)==7,word(&a));

    // FutexDefs.lean other commands: writes only linuxSyncOf aligned words.
    v=fut(x,FUTEX_REQUEUE|FUTEX_PRIVATE_FLAG,1,1,y,0);
    ck("futex REQUEUE no waiters: 0",v==0,v);
    v=fut(x,FUTEX_CMP_REQUEUE|FUTEX_PRIVATE_FLAG,1,1,y,7);
    ck("futex CMP_REQUEUE match, no waiters: 0",v==0,v);
    v=fut(x,FUTEX_CMP_REQUEUE|FUTEX_PRIVATE_FLAG,1,1,y,6);
    ck("futex CMP_REQUEUE mismatch: EAGAIN",v==-EAGAIN,v);
    v=fut(x,FUTEX_WAKE_OP|FUTEX_PRIVATE_FLAG,1,1,y,
          FUTEX_OP(FUTEX_OP_ADD,1,FUTEX_OP_CMP_EQ,5));
    ck("futex WAKE_OP no waiters: 0",v==0,v);
    ck("futex WAKE_OP adds one to second word",word(&b)==6,word(&b));
    ck("futex WAKE_OP leaves first word",word(&a)==7,word(&a));
    frame("futex WAKE_OP first guard",&a,4);
    frame("futex WAKE_OP second guard",&b,4);

    // FutexDefs.lean PI commands permit changes only to aligned word.
    putword(&a,0);
    v=fut(x,FUTEX_LOCK_PI|FUTEX_PRIVATE_FLAG,0,0,0,0);
    ck("futex LOCK_PI uncontended: 0",v==0,v);
    if(v==0) {
        ck("futex LOCK_PI owner tid",word(&a)==(uint32_t)getpid(),word(&a));
        v=fut(x,FUTEX_TRYLOCK_PI|FUTEX_PRIVATE_FLAG,0,0,0,0);
        ck("futex TRYLOCK_PI current owner: EDEADLK",v==-EDEADLK,v);
        v=fut(x,FUTEX_UNLOCK_PI|FUTEX_PRIVATE_FLAG,0,0,0,0);
        ck("futex UNLOCK_PI owner: 0",v==0,v);
        ck("futex UNLOCK_PI clears word",word(&a)==0,word(&a));
    }
    frame("futex PI word guard",&a,4);
    putword(&a,0);
    v=fut(x,FUTEX_TRYLOCK_PI|FUTEX_PRIVATE_FLAG,0,0,0,0);
    ck("futex TRYLOCK_PI uncontended: 0",v==0,v);
    if(v==0) {
        ck("futex TRYLOCK_PI owner tid",word(&a)==(uint32_t)getpid(),word(&a));
        v=fut(x,FUTEX_UNLOCK_PI|FUTEX_PRIVATE_FLAG,0,0,0,0);
        ck("TRYLOCK_PI cleanup unlock",v==0&&word(&a)==0,v);
    }
    frame("futex TRYLOCK_PI word guard",&a,4);
    putword(&a,0);
    v=fut(x,FUTEX_LOCK_PI2|FUTEX_PRIVATE_FLAG,0,0,0,0);
    ck("futex LOCK_PI2 uncontended: 0",v==0,v);
    if(v==0) {
        v=fut(x,FUTEX_UNLOCK_PI|FUTEX_PRIVATE_FLAG,0,0,0,0);
        ck("LOCK_PI2 cleanup unlock",v==0&&word(&a)==0,v);
    }
    frame("futex LOCK_PI2 word guard",&a,4);
    putword(&a,7); putword(&b,0);
    v=fut(x,FUTEX_WAIT_REQUEUE_PI|FUTEX_PRIVATE_FLAG,6,PTR(&zero),y,0);
    ck("futex WAIT_REQUEUE_PI mismatch: EAGAIN",v==-EAGAIN,v);
    v=fut(x,FUTEX_CMP_REQUEUE_PI|FUTEX_PRIVATE_FLAG,1,1,y,7);
    ck("futex CMP_REQUEUE_PI no waiters: 0",v==0,v);
    frame("futex requeue PI first guard",&a,4);
    frame("futex requeue PI second guard",&b,4);

    // FutexDefs.lean WAIT permits restart or EINTR, no user-memory writes.
    struct sigaction sa={.sa_handler=noop};
    sigemptyset(&sa.sa_mask);
    struct itimerval it={{0,20000},{0,20000}},stop={{0,0},{0,0}};
    struct timespec t={0,200000000};
    if(sigaction(SIGALRM,&sa,NULL)==0&&setitimer(ITIMER_REAL,&it,NULL)==0) {
        v=fut(x,FUTEX_WAIT|FUTEX_PRIVATE_FLAG,7,PTR(&t),0,0);
        setitimer(ITIMER_REAL,&stop,NULL);
        ck("futex WAIT interrupted: EINTR",v==-EINTR,v);
        frame("futex interrupted wait guard",&a,4);
        ck("futex interrupted wait word unchanged",word(&a)==7,word(&a));
    } else skip("futex WAIT EINTR","timer refused",-errno);
    skip("futex ENOMEM","no kernel allocation pressure",0);
}

// FutexDefs.lean WAIT success 0, WAKE bound max(val,1).
// One inherited shared word, no aliased second mapping, no other processes.
static void futex_wake_case(unsigned count) {
    struct guarded *g=mmap(NULL,4096,PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS,-1,0);
    if(g==MAP_FAILED) { skip("futex wake setup","mmap refused",-errno); return; }
    putword(g,7);
    int f[2];
    if(pipe(f)<0) { munmap(g,4096); skip("futex wake setup","pipe refused",-errno); return; }
    fflush(stdout);
    pid_t p=fork();
    if(!p) {
        bad=0; alarm(2); close(f[0]);
        if(!syncbyte(f[1],1)) { ck("child ready write",0,0); raw_exit(1,bad); }
        close(f[1]);
        struct timespec t={1,0};
        long v=fut(ptr(g),FUTEX_WAIT,7,PTR(&t),0,0);
        ck("futex child WAIT woke: 0",v==0,v);
        fflush(stdout); raw_exit(1,bad);
    }
    close(f[1]);
    if(p<0) { close(f[0]); munmap(g,4096); skip("futex wake setup","fork refused",-errno); return; }
    if(syncbyte(f[0],0)) {
        long v=0;
        struct timespec delay={0,1000000};
        for(int i=0;i<500&&v==0;i++) {
            v=fut(ptr(g),FUTEX_WAKE|HI,(ul)count|HI,0,0,0);
            if(v==0) nanosleep(&delay,NULL);
        }
        if(count==0) {
            ck("futex WAKE val zero wakes one",v==1,v);
            if(v==0) {
                long release=fut(ptr(g),FUTEX_WAKE,1,0,0,0);
                ck("futex WAKE ordinary release after zero",release==1,release);
            }
        } else ck("futex WAKE op/val|HI wakes one waiter: 1",v==1,v);
        ck("futex WAKE preserves shared word",word(g)==7,word(g));
        frame("futex WAKE shared word guard",g,4);
    } else skip("futex wake","child readiness failed",0);
    close(f[0]);
    int st;
    if(wait_owned(p,&st)&&WIFEXITED(st)) bad+=WEXITSTATUS(st);
    else ck("futex wake child did not complete",0,0);
    munmap(g,4096);
}

static void futex_wake(void) {
    futex_wake_case(1);
    futex_wake_case(0);
}

static void seccomp_tests(void) {
    struct guarded g;
    reset(&g);
    // Prctl.lean seccompWrites: notification sizes is the only copy-out, 6 bytes.
    long v=raw(SYS_seccomp,SECCOMP_GET_NOTIF_SIZES|HI,0,ptr(&g),0,0,0);
    if(v==-ENOSYS||v==-EPERM||v==-EACCES) {
        skip("seccomp notification sizes","refused",v); return;
    }
    ck("seccomp GET_NOTIF_SIZES|HI: 0",v==0,v);
    frame("seccomp notification sizes 6-byte frame",&g,6);
    v=raw(SYS_seccomp,SECCOMP_GET_NOTIF_SIZES,0,8,0,0,0);
    ck("seccomp bad sizes pointer: EFAULT",v==-EFAULT,v);
    // Prctl.lean seccompRow other query operations preserve K.
    uint32_t action=SECCOMP_RET_ALLOW;
    v=raw(SYS_seccomp,SECCOMP_GET_ACTION_AVAIL,0,PTR(&action),0,0,0);
    ck("seccomp GET_ACTION_AVAIL ALLOW: 0",v==0,v);
    ck("seccomp action input unchanged",action==SECCOMP_RET_ALLOW,action);
    action=0x12340000;
    v=raw(SYS_seccomp,SECCOMP_GET_ACTION_AVAIL,0,PTR(&action),0,0,0);
    ck("seccomp unavailable action: EOPNOTSUPP",v==-EOPNOTSUPP,v);
    v=raw(SYS_seccomp,SECCOMP_GET_ACTION_AVAIL,0,8,0,0,0);
    ck("seccomp action bad input: EFAULT",v==-EFAULT,v);
    v=raw(SYS_seccomp,99,0,0,0,0,0);
    ck("seccomp invalid operation: EINVAL",v==-EINVAL,v);
    // A filter in this isolated child only, with standard no_new_privs
    // prerequisite. It permits all calls except a harmless getpid probe.
    v=raw(SYS_prctl,PR_SET_NO_NEW_PRIVS,1,0,0,0,0);
    if(v!=0) { skip("seccomp install","no_new_privs refused",v); return; }
    struct sock_filter code[]={
        BPF_STMT(BPF_LD|BPF_W|BPF_ABS,offsetof(struct seccomp_data,nr)),
        BPF_JUMP(BPF_JMP|BPF_JEQ|BPF_K,SYS_getpid,0,1),
        BPF_STMT(BPF_RET|BPF_K,SECCOMP_RET_ERRNO|EACCES),
        BPF_STMT(BPF_RET|BPF_K,SECCOMP_RET_ALLOW),
    };
    struct sock_fprog prog={.len=(unsigned short)(sizeof(code)/sizeof(code[0])),.filter=code};
    struct sock_fprog empty={0};
    // Prctl.lean seccompErrnos EINVAL/EFAULT; no changed K on errors.
    v=raw(SYS_seccomp,SECCOMP_SET_MODE_FILTER,0,PTR(&empty),0,0,0);
    ck("seccomp empty filter: EINVAL",v==-EINVAL,v);
    v=raw(SYS_seccomp,SECCOMP_SET_MODE_FILTER,0,8,0,0,0);
    ck("seccomp bad fprog: EFAULT",v==-EFAULT,v);
    v=raw(SYS_seccomp,SECCOMP_SET_MODE_FILTER,0x80000000UL,PTR(&prog),0,0,0);
    ck("seccomp invalid flags: EINVAL",v==-EINVAL,v);

    // Prctl.lean seccompRow successful filter install pushes FprogAt.
    struct sock_filter saved[sizeof(code)/sizeof(code[0])];
    memcpy(saved,code,sizeof(code));
    struct sock_fprog saved_prog=prog;
    long before=raw(SYS_getpid,0,0,0,0,0,0);
    ck("getpid before filter",before==getpid()&&before>0,before);
    v=raw(SYS_seccomp,SECCOMP_SET_MODE_FILTER|HI,SECCOMP_FILTER_FLAG_TSYNC|HI,PTR(&prog),0,0,0);
    if(v==-EPERM||v==-EACCES||v==-ENOSYS) {
        skip("seccomp valid filter install","refused",v); return;
    }
    ck("seccomp filter TSYNC|HI install: 0",v==0,v);
    ck("seccomp program input unchanged",prog.len==saved_prog.len&&prog.filter==saved_prog.filter,prog.len);
    ck("seccomp filter instructions unchanged",!memcmp(saved,code,sizeof(code)),0);
    if(v==0) {
        v=raw(SYS_getpid,0,0,0,0,0,0);
        ck("TableDefs linuxSeccomp callback observation getpid: EACCES",v==-EACCES,v);
    }
    // End of child: filter is never installed in caller or other processes.
    skip("seccomp other errors/strict/listener mode","no privileges, notification wait or exhaustion",0);
}

int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    sigset_t s; sigemptyset(&s);
    sigaddset(&s,SIGIO); sigaddset(&s,SIGPIPE);
    if(sigprocmask(SIG_BLOCK,&s,NULL)<0) { skip("signal setup","refused",-errno); return 2; }
    child("set tid/robust",tid_and_robust);
    child("wait and exit",waits);
    child("clone",clones_and_limits);
    child("clone3",clones3);
    child("futex basic",futex_basic);
    child("futex wake",futex_wake);
    child("seccomp",seccomp_tests);
    printf("%s, %d bad\n",bad?"NOT AS EXPECTED":"all as expected",bad);
    return bad!=0;
}
