/* SPDX-License-Identifier: Apache-2.0 */
// Measures single Linux calls against the rules, with the user's own rights: signal actions, masks, the alternate stack, kill, tkill and tgkill.
// gcc -O1 -Wall -Wextra -o m signal.c && ./m     Run it in an empty folder. The output on a GB10 stands beside it.
// Exit code 0: all as the rules say. "--": not measured. An agreement here is no proof that a rule is complete.
// Group 4: Sigaction.lean, Sigprocmask.lean, Sigaltstack.lean, Kill.lean.
// All nonzero signals are sent only to our own process or a child we own.
#define _GNU_SOURCE
#include <errno.h>
#include <limits.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef unsigned long ul;
#define PTR(p) ((ul)(uintptr_t)(p))
#define HI (1UL << 32)
#define BIT(s) (1UL<<((s)-1))
#define UNBLOCKABLE (BIT(SIGKILL)|BIT(SIGSTOP))
#define UAPI_SA_FLAGS (0x1UL|0x2UL|0x4UL|0x800UL|0x04000000UL|0x08000000UL|0x10000000UL|0x40000000UL|0x80000000UL)
#define AUTODISARM 0x80000000U
static int bad,observed;

static long sc(long n, ul a, ul b, ul c, ul d) {
    register long x8 asm("x8")=n;
    register ul x0 asm("x0")=a,x1 asm("x1")=b,x2 asm("x2")=c;
    register ul x3 asm("x3")=d,x4 asm("x4")=0,x5 asm("x5")=0;
    asm volatile("svc 0" : "+r"(x0)
                 : "r"(x8),"r"(x1),"r"(x2),"r"(x3),"r"(x4),"r"(x5)
                 : "memory","cc");
    return (long)x0;
}
static void ck(const char *label,int ok,long got) {
    printf("%s %-73s %ld\n",ok?"ok ":"BAD",label,got);
    bad+=!ok;
}
static void skip(const char *label,const char *why) {
    printf("--  %-73s %s\n",label,why);
}
static void child(const char *label,void (*fn)(void)) {
    fflush(stdout);
    pid_t p=fork();
    if(p<0) { skip(label,"fork refused"); return; }
    if(!p) {
        bad=0;
        sigset_t a;
        sigemptyset(&a); sigaddset(&a,SIGALRM);
        sigprocmask(SIG_UNBLOCK,&a,NULL);
        alarm(4);
        fn();
        fflush(stdout); _exit(bad>125?125:bad);
    }
    int st;
    while(waitpid(p,&st,0)<0) {
        if(errno==EINTR) continue;
        skip(label,"waitpid failed"); return;
    }
    if(WIFEXITED(st)) bad+=WEXITSTATUS(st);
    else ck(label,0,st);
}

// Explicit arm64 ABI layouts from the definitions.
struct action { ul handler,flags,restorer,mask; };
struct alt { ul sp; uint32_t flags,pad; ul size; };
_Static_assert(sizeof(struct action)==32,"action layout");
_Static_assert(sizeof(struct alt)==24,"alt stack layout");
struct guarded { _Alignas(16) unsigned char b[16+64+16]; };
static void reset(struct guarded *g) { memset(g->b,0xa5,sizeof(g->b)); }
static ul ptr(struct guarded *g) { return PTR(g->b+16); }
static int fill(const unsigned char *p,size_t n) {
    for(size_t j=0;j<n;j++) if(p[j]!=0xa5) return 0;
    return 1;
}
static void frame(const char *label,struct guarded *g,size_t n) {
    ck(label,n<=64&&fill(g->b,16)&&fill(g->b+16+n,sizeof(g->b)-16-n),0);
}
static struct action loadact(struct guarded *g) {
    struct action a; memcpy(&a,g->b+16,sizeof(a)); return a;
}
static struct alt loadalt(struct guarded *g) {
    struct alt a; memcpy(&a,g->b+16,sizeof(a)); return a;
}
static ul loadmask(struct guarded *g) {
    ul m; memcpy(&m,g->b+16,8); return m;
}
static long sa(ul sig,ul act,ul old,ul n) { return sc(SYS_rt_sigaction,sig,act,old,n); }
static long sm(ul how,ul set,ul old,ul n) { return sc(SYS_rt_sigprocmask,how,set,old,n); }
static long ss(ul new,ul old) { return sc(SYS_sigaltstack,new,old,0,0); }
static long send(int which,ul pid,ul sig) {
    if(which==0) return sc(SYS_kill,pid,sig,0,0);
    if(which==1) return sc(SYS_tkill,pid,sig,0,0);
    return sc(SYS_tgkill,pid,pid,sig,0);
}
static const char *names[]={"kill","tkill","tgkill"};

static int pending(int sig) {
    sigset_t p;
    sigemptyset(&p);
    return sigpending(&p)==0?sigismember(&p,sig):-1;
}
static long pending_bits(ul *bits) {
    *bits=0;
    return sc(SYS_rt_sigpending,PTR(bits),8,0,0);
}
static void drain(int sig) {
    sigset_t s; sigemptyset(&s); sigaddset(&s,sig);
    struct timespec t={0,0};
    while(sigtimedwait(&s,NULL,&t)==sig) {}
}
static void noop(int sig) { (void)sig; }
static int harmless(int sig) {
    struct sigaction a={.sa_handler=noop};
    sigemptyset(&a.sa_mask);
    if(sigaction(sig,&a,NULL)<0) return 0;
    return 1;
}
static int block(int sig) {
    ul m=BIT(sig);
    return sm(SIG_BLOCK,PTR(&m),0,8)==0;
}
static void namedcheck(int which,const char *suffix,int ok,long got) {
    char label[100];
    snprintf(label,sizeof(label),"%s %s",names[which],suffix);
    ck(label,ok,got);
}

static void actions(void) {
    struct guarded g;
    struct action old={0}, act={0}, got;
    long v;
    // Sigaction.lean sigactionRow: query old 32 bytes, low 32-bit signal number.
    reset(&g);
    v=sa(SIGUSR1|HI,0,ptr(&g),8);
    ck("rt_sigaction USR1|HI query: 0",v==0,v);
    frame("rt_sigaction 32-byte old frame",&g,32);
    if(v!=0) return;
    old=loadact(&g);
    if(!block(SIGUSR1)) { skip("sigaction pending cases","block refused"); return; }

    // Sigaction.lean dispOf cuts flags to UAPI_SA_FLAGS, removes unblockable.
    // Ignored handler safe even if a signal arrives. No custom restorer invoked.
    act.handler=1;
    act.flags=SA_RESTART|SA_ONSTACK|HI|0x400UL;
    act.mask=BIT(SIGUSR2)|UNBLOCKABLE;
    struct action copy=act;
    reset(&g);
    v=sa(SIGUSR1|HI,PTR(&act),ptr(&g),8);
    ck("rt_sigaction install ignored action: 0",v==0,v);
    ck("rt_sigaction input unchanged",!memcmp(&act,&copy,sizeof(act)),0);
    frame("rt_sigaction install old frame",&g,32);
    got=loadact(&g);
    ck("rt_sigaction install returns previous action",!memcmp(&got,&old,sizeof(old)),0);
    reset(&g);
    v=sa(SIGUSR1,0,ptr(&g),8);
    ck("rt_sigaction installed query: 0",v==0,v);
    frame("rt_sigaction installed query frame",&g,32);
    got=loadact(&g);
    ck("rt_sigaction handler/restorer exact",got.handler==act.handler&&got.restorer==act.restorer,(long)got.handler);
    ck("rt_sigaction flags cut to UAPI_SA_FLAGS",got.flags==(act.flags&UAPI_SA_FLAGS),(long)got.flags);
    ck("rt_sigaction KILL/STOP removed from mask",got.mask==(act.mask&~UNBLOCKABLE),(long)got.mask);

    // Sigaction.lean size error before reading act; invalid sig and kernelOnly.
    reset(&g);
    v=sa(SIGUSR1,8,ptr(&g),8|HI);
    ck("rt_sigaction size 8|HI: EINVAL before act access",v==-EINVAL,v);
    frame("rt_sigaction size EINVAL writes none",&g,0);
    reset(&g);
    v=sa(SIGUSR1,8,ptr(&g),8);
    ck("rt_sigaction bad act: EFAULT",v==-EFAULT,v);
    frame("rt_sigaction bad act writes none",&g,0);
    reset(&g);
    v=sa(0,PTR(&act),ptr(&g),8);
    ck("rt_sigaction sig zero: EINVAL",v==-EINVAL,v);
    frame("rt_sigaction invalid sig writes none",&g,0);
    v=sa(65,PTR(&act),0,8);
    ck("rt_sigaction sig 65: EINVAL",v==-EINVAL,v);
    v=sa((ul)-1,PTR(&act),0,8);
    ck("rt_sigaction sig -1: EINVAL",v==-EINVAL,v);
    reset(&g);
    v=sa(SIGKILL,PTR(&act),ptr(&g),8);
    ck("rt_sigaction set KILL: EINVAL",v==-EINVAL,v);
    frame("rt_sigaction set KILL writes none",&g,0);
    v=sa(SIGSTOP,PTR(&act),0,8);
    ck("rt_sigaction set STOP: EINVAL",v==-EINVAL,v);
    reset(&g);
    v=sa(SIGKILL,0,ptr(&g),8);
    ck("rt_sigaction query KILL: 0",v==0,v);
    frame("rt_sigaction query KILL frame",&g,32);
    got=loadact(&g);
    ck("KILL default action",!got.handler&&!got.flags&&!got.restorer&&!got.mask,got.handler);
    v=sa(SIGUSR1,0,8,8);
    ck("rt_sigaction bad old output: EFAULT",v==-EFAULT,v);
    reset(&g);
    v=sa(SIGUSR1,0,ptr(&g),8);
    ck("rt_sigaction query after errors: 0",v==0,v);
    frame("rt_sigaction after errors frame",&g,32);
    got=loadact(&g);
    ck("rt_sigaction invalid input leaves previous action",
       got.handler==1&&got.restorer==copy.restorer&&got.flags==(copy.flags&UAPI_SA_FLAGS)&&got.mask==(copy.mask&~UNBLOCKABLE),(long)got.handler);

    // Sigaction.lean old copy failure may leave new action installed.
    // Set default, then queue only while blocked.
    struct action dfl={0};
    v=sa(SIGUSR1,PTR(&dfl),8,8);
    ck("rt_sigaction valid new, bad old: EFAULT",v==-EFAULT,v);
    reset(&g);
    v=sa(SIGUSR1,0,ptr(&g),8);
    ck("rt_sigaction query after copy failure: 0",v==0,v);
    got=loadact(&g);
    ck("rt_sigaction new default installed despite EFAULT",!got.handler&&!got.flags&&!got.restorer&&!got.mask,(long)got.handler);
    frame("rt_sigaction query after EFAULT frame",&g,32);

    // Sigaction.lean installAction flushes both thread and shared pending
    // when handlerIgnored (SIG_IGN, or SIG_DFL for a normally ignored signal).
    if(!harmless(SIGUSR1)) { skip("SIG_IGN flush","handler setup refused"); return; }
    v=send(0,(ul)getpid(),SIGUSR1);
    ck("rt_sigaction prep kill self: 0",v==0,v);
    v=send(1,(ul)getpid(),SIGUSR1);
    ck("rt_sigaction prep tkill self: 0",v==0,v);
    observed=pending(SIGUSR1);
    ck("rt_sigaction blocked USR1 pending before ignore",observed==1,observed);
    v=sa(SIGUSR1,PTR(&act),0,8);
    ck("rt_sigaction SIG_IGN installs: 0",v==0,v);
    observed=pending(SIGUSR1);
    ck("rt_sigaction SIG_IGN flushes pending USR1",observed==0,observed);
    if(block(SIGCHLD)&&harmless(SIGCHLD)) {
        v=send(0,(ul)getpid(),SIGCHLD);
        ck("rt_sigaction prep blocked CHLD: 0",v==0,v);
        observed=pending(SIGCHLD);
        ck("rt_sigaction CHLD pending before default",observed==1,observed);
        v=sa(SIGCHLD,PTR(&dfl),0,8);
        ck("rt_sigaction default CHLD install: 0",v==0,v);
        observed=pending(SIGCHLD);
        ck("rt_sigaction default ignored CHLD flushes pending",observed==0,observed);
    } else skip("CHLD flush","setup refused");
    skip("rt_sigaction SA_IMMUTABLE","kernel-only current action flag");
}

static void masks(void) {
    struct guarded g;
    ul orig=0, now, arg=BIT(SIGUSR1)|UNBLOCKABLE, previous;
    long v;
    // Sigprocmask.lean sigprocmaskRow: old mask 8 bytes, NULL set ignores how.
    reset(&g);
    v=sm(INT_MAX,0,ptr(&g),8);
    ck("rt_sigprocmask NULL set invalid how: 0",v==0,v);
    frame("rt_sigprocmask query frame",&g,8);
    if(v!=0) return;
    orig=loadmask(&g);
    previous=arg;
    reset(&g);
    v=sm(SIG_BLOCK|HI,PTR(&arg),ptr(&g),8);
    ck("rt_sigprocmask BLOCK|HI: 0",v==0,v);
    frame("rt_sigprocmask BLOCK old frame",&g,8);
    ck("rt_sigprocmask BLOCK previous exact",loadmask(&g)==orig,(long)loadmask(&g));
    ck("rt_sigprocmask input untouched",arg==previous,0);
    now=0;
    v=sm(0,0,PTR(&now),8);
    ck("rt_sigprocmask query blocked mask: 0",v==0,v);
    ck("rt_sigprocmask BLOCK union without KILL/STOP",now==(orig|BIT(SIGUSR1)),(long)now);

    // Sigprocmask.lean newMask for UNBLOCK and SETMASK.
    ul remove=BIT(SIGUSR1);
    reset(&g);
    v=sm(SIG_UNBLOCK|HI,PTR(&remove),ptr(&g),8);
    ck("rt_sigprocmask UNBLOCK|HI: 0",v==0,v);
    frame("rt_sigprocmask UNBLOCK frame",&g,8);
    ck("rt_sigprocmask UNBLOCK old exact",loadmask(&g)==now,(long)loadmask(&g));
    ul unblocked=now&~BIT(SIGUSR1);
    now=~unblocked;
    v=sm(0,0,PTR(&now),8);
    ck("rt_sigprocmask query unblocked mask: 0",v==0,v);
    ck("rt_sigprocmask UNBLOCK difference",now==unblocked,(long)now);
    arg=(orig&~BIT(SIGUSR1))|BIT(SIGUSR2)|UNBLOCKABLE;
    reset(&g);
    v=sm(SIG_SETMASK|HI,PTR(&arg),ptr(&g),8);
    ck("rt_sigprocmask SETMASK|HI: 0",v==0,v);
    frame("rt_sigprocmask SETMASK frame",&g,8);
    ck("rt_sigprocmask SETMASK old exact",loadmask(&g)==now,(long)loadmask(&g));
    now=0;
    v=sm(0,0,PTR(&now),8);
    ck("rt_sigprocmask query set mask: 0",v==0,v);
    ck("rt_sigprocmask SETMASK strips unblockable",now==((orig&~(UNBLOCKABLE|BIT(SIGUSR1)))|BIT(SIGUSR2)),(long)now);

    // Sigprocmask.lean errors retain K unless old copy fails after update.
    reset(&g);
    v=sm(SIG_SETMASK,8,ptr(&g),8|HI);
    ck("rt_sigprocmask size 8|HI: EINVAL",v==-EINVAL,v);
    frame("rt_sigprocmask invalid size writes none",&g,0);
    reset(&g);
    v=sm(SIG_SETMASK,8,ptr(&g),8);
    ck("rt_sigprocmask invalid set: EFAULT",v==-EFAULT,v);
    frame("rt_sigprocmask invalid set writes none",&g,0);
    reset(&g);
    v=sm(99,PTR(&arg),ptr(&g),8);
    ck("rt_sigprocmask invalid how: EINVAL",v==-EINVAL,v);
    frame("rt_sigprocmask invalid how writes none",&g,0);
    ul after=0;
    v=sm(0,0,PTR(&after),8);
    ck("rt_sigprocmask query after errors: 0",v==0,v);
    ck("rt_sigprocmask bad inputs leave mask",after==now,(long)after);
    arg=BIT(SIGUSR1);
    v=sm(SIG_BLOCK,PTR(&arg),8,8);
    ck("rt_sigprocmask valid input bad old: EFAULT",v==-EFAULT,v);
    after=~(now|BIT(SIGUSR1));
    v=sm(0,0,PTR(&after),8);
    ck("rt_sigprocmask query after EFAULT: 0",v==0,v);
    ck("rt_sigprocmask new mask installed despite EFAULT",after==(now|BIT(SIGUSR1)),(long)after);

    // Blocked signal stays pending when a query occurs.
    if(harmless(SIGUSR1)) {
        v=send(0,(ul)getpid(),SIGUSR1);
        ck("rt_sigprocmask prep pending USR1: 0",v==0,v);
        observed=pending(SIGUSR1);
        ck("rt_sigprocmask USR1 pending before call",observed==1,observed);
        v=sm(0,0,0,8);
        ck("rt_sigprocmask query NULL output: 0",v==0,v);
        observed=pending(SIGUSR1);
        ck("rt_sigprocmask query preserves pending USR1",observed==1,observed);
        drain(SIGUSR1);
    } else skip("pending USR1","handler setup refused");
    sm(SIG_SETMASK,PTR(&orig),0,8);
}

static _Alignas(16) unsigned char altmem[65536];
static _Alignas(16) unsigned char altmem2[65536];
static volatile sig_atomic_t alt_seen, alt_query_flags, alt_fields, alt_change_result;
static void on_alt(int sig) {
    (void)sig;
    volatile unsigned char here=0;
    alt_seen=PTR(&here)>=PTR(altmem)&&PTR(&here)<PTR(altmem)+sizeof(altmem);
    struct alt old={.pad=UINT32_MAX}, disable={.flags=SS_DISABLE};
    long q=ss(0,PTR(&old));
    alt_fields=old.sp==PTR(altmem)&&old.size==sizeof(altmem)&&old.pad==0;
    alt_query_flags=q==0?(sig_atomic_t)old.flags:-1;
    alt_change_result=(sig_atomic_t)ss(PTR(&disable),0);
}
static void stacks(void) {
    struct guarded g;
    struct alt cur, act={.sp=PTR(altmem),.size=sizeof(altmem)}, next;
    long v;
    // Sigaltstack.lean sigaltstackRow: optional 24-byte output, exact fields.
    reset(&g);
    v=ss(0,ptr(&g));
    ck("sigaltstack query initial: 0",v==0,v);
    frame("sigaltstack initial query 24-byte frame",&g,24);
    if(v!=0) return;
    cur=loadalt(&g);
    ck("sigaltstack initial flags high word",cur.pad==0,cur.pad);
    reset(&g);
    v=ss(PTR(&act),ptr(&g));
    ck("sigaltstack install 64KiB: 0",v==0,v);
    frame("sigaltstack install old 24-byte frame",&g,24);
    next=loadalt(&g);
    ck("sigaltstack old exact fields",
       !next.pad&&next.sp==cur.sp&&next.flags==cur.flags&&next.size==cur.size,0);
    if(v!=0) return;
    reset(&g);
    v=ss(0,ptr(&g));
    ck("sigaltstack query installed: 0",v==0,v);
    frame("sigaltstack installed query frame",&g,24);
    next=loadalt(&g);
    ck("sigaltstack installed fields",!next.pad&&next.sp==PTR(altmem)&&next.flags==0&&next.size==sizeof(altmem),(long)next.size);
    v=ss(PTR(&act),0);
    ck("sigaltstack same request: 0",v==0,v);

    // Sigaltstack.lean altStackUpdate: EFAULT/EINVAL/ENOMEM; error leaves K unchanged.
    reset(&g);
    v=ss(8,ptr(&g));
    ck("sigaltstack bad input: EFAULT",v==-EFAULT,v);
    frame("sigaltstack bad input writes none",&g,0);
    struct alt invalid=act;
    invalid.flags=4;
    reset(&g);
    v=ss(PTR(&invalid),ptr(&g));
    ck("sigaltstack invalid flags: EINVAL",v==-EINVAL,v);
    frame("sigaltstack invalid mode writes none",&g,0);
    invalid=act;
    invalid.size=5119;
    reset(&g);
    v=ss(PTR(&invalid),ptr(&g));
    ck("sigaltstack size 5119: ENOMEM",v==-ENOMEM,v);
    frame("sigaltstack too small writes none",&g,0);
    reset(&g);
    v=ss(0,ptr(&g));
    next=loadalt(&g);
    ck("sigaltstack unchanged after input errors",v==0&&!next.pad&&next.sp==PTR(altmem)&&next.flags==0&&next.size==sizeof(altmem),v);
    frame("sigaltstack after errors frame",&g,24);
    invalid.size=5120;
    v=ss(PTR(&invalid),0);
    ck("sigaltstack minimum size 5120: 0 (rule)",v==0,v);
    // Restore a large stack before any signal can select it.
    v=ss(PTR(&act),0);
    ck("sigaltstack restore large stack: 0",v==0,v);
    invalid=act;
    invalid.flags=SS_ONSTACK;
    v=ss(PTR(&invalid),0);
    ck("sigaltstack SS_ONSTACK mode outside stack: 0",v==0,v);
    reset(&g);
    v=ss(0,ptr(&g));
    ck("sigaltstack query SS_ONSTACK outside: 0",v==0,v);
    next=loadalt(&g);
    ck("sigaltstack reported flags outside stack: 0",!next.pad&&next.sp==PTR(altmem)&&next.size==sizeof(altmem)&&next.flags==0,next.flags);
    frame("sigaltstack mode query frame",&g,24);

    // Sigaltstack.lean old copy EFAULT may leave changed stack.
    invalid=act;
    invalid.sp=PTR(altmem2);
    v=ss(PTR(&invalid),8);
    ck("sigaltstack valid new bad old: EFAULT",v==-EFAULT,v);
    reset(&g);
    v=ss(0,ptr(&g));
    ck("sigaltstack query after copy error: 0",v==0,v);
    frame("sigaltstack query after EFAULT frame",&g,24);
    next=loadalt(&g);
    ck("sigaltstack new sp installed despite EFAULT",!next.pad&&next.sp==PTR(altmem2)&&next.flags==0&&next.size==sizeof(altmem2),(long)next.sp);

    // Sigaltstack.lean SS_AUTODISARM report flag.
    invalid=act;
    invalid.flags=AUTODISARM;
    v=ss(PTR(&invalid),0);
    ck("sigaltstack AUTODISARM install: 0",v==0,v);
    reset(&g);
    v=ss(0,ptr(&g));
    ck("sigaltstack AUTODISARM query: 0",v==0,v);
    next=loadalt(&g);
    ck("sigaltstack reported AUTODISARM outside stack",!next.pad&&next.sp==PTR(altmem)&&next.size==sizeof(altmem)&&next.flags==AUTODISARM,next.flags);
    frame("sigaltstack AUTODISARM query frame",&g,24);

    // Sigaltstack.lean onSigStack and EPERM. Use libc handler/trampoline,
    // observe state from ordinary signal handler; never edit the frame.
    v=ss(PTR(&act),0);
    ck("sigaltstack regular stack for handler: 0",v==0,v);
    if(v==0) {
        struct sigaction action={.sa_handler=on_alt,.sa_flags=SA_ONSTACK};
        sigemptyset(&action.sa_mask);
        ul mask=BIT(SIGUSR2);
        if(sigaction(SIGUSR2,&action,NULL)==0&&sm(SIG_UNBLOCK,PTR(&mask),0,8)==0) {
            alt_seen=0; alt_query_flags=-1; alt_change_result=0;
            v=send(0,(ul)getpid(),SIGUSR2);
            ck("sigaltstack enter own handler: 0",v==0,v);
            ck("sigaltstack handler on alternate stack",alt_seen==1,alt_seen);
            ck("sigaltstack handler reports SS_ONSTACK",alt_fields&&alt_query_flags==SS_ONSTACK,alt_query_flags);
            ck("sigaltstack change while on stack: EPERM",alt_change_result==-EPERM,alt_change_result);
        } else skip("sigaltstack EPERM","handler setup refused");
    }
    struct alt disable={.sp=PTR(altmem2),.flags=SS_DISABLE,.size=sizeof(altmem2)};
    v=ss(PTR(&disable),0);
    ck("sigaltstack disable: 0",v==0,v);
    reset(&g);
    v=ss(0,ptr(&g));
    ck("sigaltstack disabled query: 0",v==0,v);
    next=loadalt(&g);
    ck("sigaltstack disabled clears sp/size",!next.pad&&next.sp==0&&next.size==0&&next.flags==SS_DISABLE,(long)next.size);
    frame("sigaltstack disabled query frame",&g,24);
}

static void self_signals(void) {
    ul me=(ul)getpid();
    if(!block(SIGUSR1)||!harmless(SIGUSR1)) {
        skip("self signals","mask or handler refused"); return;
    }
    for(int k=0;k<3;k++) {
        drain(SIGUSR1);
        // Kill.lean SignalCall/threadKill: signal zero checks only, success 0.
        ul pre,post;
        long sample=pending_bits(&pre);
        long v=send(k,me|HI,HI);
        long sampled=pending_bits(&post);
        namedcheck(k,"pid|HI, sig 0|HI: 0",v==0,v);
        namedcheck(k,"sig zero enqueues nothing",sample==0&&sampled==0&&pre==post&&!(post&BIT(SIGUSR1)),(long)post);
        // Kill.lean SentProc/SentThr: optional pending signal, no other change.
        v=send(k,me|HI,SIGUSR1|HI);
        namedcheck(k,"self USR1|HI: 0",v==0,v);
        observed=pending(SIGUSR1);
        namedcheck(k,"blocked USR1 pending",observed==1,observed);
        int before=pending(SIGUSR1);
        v=send(k,me,65);
        namedcheck(k,"invalid signal 65: EINVAL",v==-EINVAL,v);
        observed=pending(SIGUSR1);
        namedcheck(k,"error leaves pending USR1",before==1&&observed==before,observed);
        v=send(k,me,(ul)-1);
        namedcheck(k,"invalid signal -1: EINVAL",v==-EINVAL,v);
        drain(SIGUSR1);
        // Signal zero cannot deliver a signal to any target.
        v=send(k,INT_MAX,0);
        namedcheck(k,"impossible pid, signal zero: ESRCH",v==-ESRCH,v);
    }
    // Kill.lean threadKill positive tid; tgkillRow positive tgid.
    long v=sc(SYS_tkill,0,0,0,0);
    ck("tkill tid 0, signal zero: EINVAL",v==-EINVAL,v);
    v=sc(SYS_tkill,(ul)-1,0,0,0);
    ck("tkill negative tid, signal zero: EINVAL",v==-EINVAL,v);
    v=sc(SYS_tgkill,0,me,0,0);
    ck("tgkill tgid 0, signal zero: EINVAL",v==-EINVAL,v);
    v=sc(SYS_tgkill,me,0,0,0);
    ck("tgkill tid 0, signal zero: EINVAL",v==-EINVAL,v);
    v=sc(SYS_tgkill,INT_MAX,me,0,0);
    ck("tgkill wrong group for self, signal zero: ESRCH",v==-ESRCH,v);
    skip("kill/tkill/tgkill EACCES/ENOENT/ENOMEM/EPERM","no other users, policies or exhaustion");
}

static void cancellation(void) {
    // Kill.lean SentProc/SentThr permit only adding the named signal.
    // Block both job-control signals and install harmless handlers, so
    // neither can stop this process even if mask setup were lost.
    if(!block(SIGTSTP)||!block(SIGCONT)||!harmless(SIGTSTP)||!harmless(SIGCONT)) {
        skip("job-control pending cancellation","setup refused"); return;
    }
    ul mask=0;
    long mask_result=sm(0,0,PTR(&mask),8);
    ck("job-control test confirms both signals blocked",
       mask_result==0&&(mask&(BIT(SIGTSTP)|BIT(SIGCONT)))==(BIT(SIGTSTP)|BIT(SIGCONT)),(long)mask);
    if(mask_result!=0||(mask&(BIT(SIGTSTP)|BIT(SIGCONT)))!=(BIT(SIGTSTP)|BIT(SIGCONT))) return;
    for(int k=0;k<3;k++) {
        drain(SIGTSTP); drain(SIGCONT);
        ul me=(ul)getpid();
        long v=send(k,me,SIGTSTP);
        namedcheck(k,"blocked TSTP send: 0",v==0,v);
        int before=pending(SIGTSTP);
        namedcheck(k,"TSTP pending before CONT",before==1,before);
        if(before==1) {
            v=send(k,me,SIGCONT);
            namedcheck(k,"blocked CONT send: 0",v==0,v);
            observed=pending(SIGTSTP);
            namedcheck(k,"CONT takes old pending TSTP out",observed==0,observed);
            observed=pending(SIGCONT);
            namedcheck(k,"CONT pending",observed==1,observed);
        }
        drain(SIGTSTP); drain(SIGCONT);
        v=send(k,me,SIGCONT);
        namedcheck(k,"blocked CONT send first: 0",v==0,v);
        before=pending(SIGCONT);
        namedcheck(k,"CONT pending before TSTP",before==1,before);
        if(before==1) {
            v=send(k,me,SIGTSTP);
            namedcheck(k,"blocked TSTP send second: 0",v==0,v);
            observed=pending(SIGCONT);
            namedcheck(k,"TSTP takes old pending CONT out",observed==0,observed);
            observed=pending(SIGTSTP);
            namedcheck(k,"TSTP pending",observed==1,observed);
        }
        drain(SIGTSTP); drain(SIGCONT);
    }
}

static void real_time(void) {
    // Kill.lean killErrnos EAGAIN. Lower own queue limit to zero rather
    // than filling a shared user resource.
    int s=SIGRTMIN;
    if(!block(s)||!harmless(s)) { skip("real-time queue limit","setup refused"); return; }
    struct rlimit lim;
    if(getrlimit(RLIMIT_SIGPENDING,&lim)<0) { skip("real-time queue limit","getrlimit refused"); return; }
    lim.rlim_cur=0;
    if(setrlimit(RLIMIT_SIGPENDING,&lim)<0) { skip("real-time queue limit","lowering refused"); return; }
    for(int k=0;k<3;k++) {
        drain(s);
        long v=send(k,(ul)getpid(),(ul)s);
        namedcheck(k,k==0?"real-time signal at zero queue limit: 0":"real-time signal at zero queue limit: EAGAIN",
                   k==0?v==0:v==-EAGAIN,v);
        observed=pending(s);
        if(v==-EAGAIN) namedcheck(k,"EAGAIN leaves RT signal absent",observed==0,observed);
        else namedcheck(k,"RT signal pending",observed==1,observed);
    }
}

static int syncbyte(int fd,int send_it) {
    unsigned char b=0x51;
    ssize_t n;
    do { n=send_it?write(fd,&b,1):read(fd,&b,1); } while(n<0&&errno==EINTR);
    return n==1;
}

static void send_to_child(void) {
    // Kill.lean killRow/threadKill: signaling an owned separate process
    // does not add signals to the sender's K. Child verifies pending.
    int ready[2],go[2];
    if(pipe(ready)<0) { skip("send to child","pipe refused"); return; }
    if(pipe(go)<0) { close(ready[0]); close(ready[1]); skip("send to child","pipe refused"); return; }
    fflush(stdout);
    pid_t p=fork();
    if(p<0) {
        close(ready[0]);close(ready[1]);close(go[0]);close(go[1]);
        skip("send to child","fork refused"); return;
    }
    const int sigs[]={SIGUSR1,SIGUSR2,SIGWINCH};
    if(p==0) {
        bad=0; alarm(3);
        close(ready[0]);close(go[1]);
        for(int k=0;k<3;k++) if(!block(sigs[k])||!harmless(sigs[k])) _exit(2);
        if(!syncbyte(ready[1],1)||!syncbyte(go[0],0)) _exit(2);
        for(int k=0;k<3;k++) namedcheck(k,"receiver setup observation (outside sender rule)",pending(sigs[k])==1,pending(sigs[k]));
        fflush(stdout); _exit(bad);
    }
    close(ready[1]);close(go[0]);
    if(syncbyte(ready[0],0)) {
        for(int k=0;k<3;k++) {
            ul pre,post;
            long prior=pending_bits(&pre);
            long v=send(k,(ul)p,(ul)sigs[k]);
            namedcheck(k,"owned child send: 0",v==0,v);
            namedcheck(k,"sender's pending set unchanged",prior==0&&pending_bits(&post)==0&&post==pre,(long)pre);
        }
        if(!syncbyte(go[1],1)) skip("send to child","sync write failed");
    } else skip("send to child","child setup failed");
    close(ready[0]);close(go[1]);
    int st;
    while(waitpid(p,&st,0)<0) {
        if(errno==EINTR) continue;
        skip("send to child","waitpid refused"); return;
    }
    if(WIFEXITED(st)) bad+=WEXITSTATUS(st);
    else ck("owned child did not complete",0,st);
}

int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    child("rt_sigaction",actions);
    child("rt_sigprocmask",masks);
    child("sigaltstack",stacks);
    child("signal self",self_signals);
    child("pending cancellation",cancellation);
    child("real-time queue",real_time);
    child("owned child signals",send_to_child);
    printf("%s, %d bad\n",bad?"NOT AS EXPECTED":"all as expected",bad);
    return bad!=0;
}
