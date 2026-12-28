/* SPDX-License-Identifier: Apache-2.0 */
// Measures single Linux calls against the rules, with the user's own rights: mmap, munmap, mprotect, brk, madvise, mremap and mlockall.
// gcc -O1 -Wall -Wextra -o m space.c && ./m     Run it in an empty folder. The output on a GB10 stands beside it.
// Exit code 0: all as the rules say. "--": not measured. An agreement here is no proof that a rule is complete.
// Rules: Mmap.lean, Munmap.lean, Mprotect.lean, Brk.lean, Madvise.lean, Mremap.lean and Fd.lean (mlockall).
// No accesses to unmapped or inaccessible memory. Check holes with
// MAP_FIXED_NOREPLACE, using only addresses in our own former mappings.
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <signal.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

typedef unsigned long ul;
typedef unsigned char byte;
#define PTR(p) ((ul)(uintptr_t)(p))
#define P 4096UL
#define HI (1UL << 32)
#define ANON (MAP_PRIVATE | MAP_ANONYMOUS)
#define RW (PROT_READ | PROT_WRITE)
#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000
#endif
#ifndef MAP_SHARED_VALIDATE
#define MAP_SHARED_VALIDATE 3
#endif
#ifndef MAP_SYNC
#define MAP_SYNC 0x80000
#endif

static int bad;
static int fw = -1, fr = -1;
static void ck(const char *name, int ok, long v) {
    printf("%s %-71s %ld\n", ok ? "ok " : "BAD", name, v);
    bad += !ok;
}
static void skip(const char *name, const char *why, long v) {
    printf("--  %-71s %s (%ld)\n", name, why, v);
}
static int success(long v) { return v >= 0; }

static long raw(long n, ul a, ul b, ul c, ul d, ul e, ul f) {
    register long x8 asm("x8") = n;
    register ul x0 asm("x0") = a, x1 asm("x1") = b, x2 asm("x2") = c;
    register ul x3 asm("x3") = d, x4 asm("x4") = e, x5 asm("x5") = f;
    asm volatile("svc 0" : "+r"(x0)
                 : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5)
                 : "memory", "cc");
    return (long)x0;
}

// Each row keeps signal state. Block and sample controlled asynchronous signals.
static long sc(long n, ul a, ul b, ul c, ul d, ul e, ul f) {
    sigset_t before, after;
    sigemptyset(&before);
    sigemptyset(&after);
    int known = sigpending(&before) == 0;
    long v = raw(n,a,b,c,d,e,f);
    if (known && sigpending(&after) == 0) {
        int changed = 0;
        for (int s=1; s<NSIG; s++)
            if (sigismember(&before,s)<0 || sigismember(&before,s) != sigismember(&after,s)) changed = s;
        char label[80];
        snprintf(label,sizeof(label),"  syscall %ld pending signals unchanged",n);
        ck(label,changed == 0,changed);
    } else ck("pending sample failed",0,n);
    return v;
}

static long map(ul at, ul n, ul prot, ul flags, ul fd, ul off) {
    long v=sc(SYS_mmap,at,n,prot,flags,fd,off);
    if(success(v)) ck("mmap returned aligned address",(ul)v%P==0,v);
    return v;
}
static long unmap(ul at, ul n) {
    return sc(SYS_munmap,at,n,0,0,0,0);
}
static long protect(ul at, ul n, ul prot) {
    return sc(SYS_mprotect,at,n,prot,0,0,0);
}
static long advise(ul at, ul n, ul advice) {
    return sc(SYS_madvise,at,n,advice,0,0,0);
}
static int all(const byte *p, size_t n, byte val) {
    for (size_t i=0; i<n; i++) if (p[i] != val) return 0;
    return 1;
}
static byte *anon_pages(ul n) {
    long v = map(0,n,RW,ANON,(ul)-1,0);
    if (!success(v)) { skip("anonymous mapping setup","refused",v); return NULL; }
    return (byte *)(ul)v;
}

// The address must be an owned hole or a currently mapped owned page.
// A zero-filled fresh mapping is checked only after a successful return.
static void hole(ul addr, const char *label) {
    long v = map(addr,P,RW,ANON|MAP_FIXED_NOREPLACE,(ul)-1,0);
    ck(label,v == (long)addr,v);
    if (success(v)) {
        ck("  fresh hole mapping reads zero",all((byte *)(ul)v,P,0),0);
        long cleanup=unmap((ul)v,P);
        ck("release fresh hole mapping",cleanup==0,cleanup);
    }
}

static void child(const char *label, void (*fn)(void)) {
    fflush(stdout);
    pid_t p=fork();
    if (p<0) { skip(label,"fork refused",-errno); return; }
    if (!p) {
        bad=0;
        alarm(4);
        fn();
        fflush(stdout);
        _exit(bad>125?125:bad);
    }
    int st;
    while (waitpid(p,&st,0)<0) {
        if (errno==EINTR) continue;
        ck(label,0,-errno); return;
    }
    if (WIFEXITED(st)) bad+=WEXITSTATUS(st);
    else ck(label,0,st);
}

static void mappings(void) {
    // Mmap.lean mmapRow: page alignment, rounded length, zero private anonymous,
    // fixed exact address, no-replace overlap EEXIST and prior contents preserved.
    byte *p=anon_pages(3*P);
    if (!p) return;
    ck("mmap anonymous page aligned",PTR(p)%P==0,(long)PTR(p));
    ck("mmap anonymous initial content zero",all(p,3*P,0),0);
    memset(p,0x11,P); memset(p+P,0x22,P); memset(p+2*P,0x33,P);
    long v=map(PTR(p+P),1,RW,ANON|MAP_FIXED_NOREPLACE,(ul)-1,0);
    ck("mmap NOREPLACE overlap: EEXIST",v==-EEXIST,v);
    if (success(v)) {
        if ((ul)v != PTR(p+P)) unmap((ul)v,P);
    } else ck("mmap EEXIST preserves old page",all(p+P,P,0x22),0);

    v=map(PTR(p+P),1,RW,ANON|MAP_FIXED,(ul)-1,0);
    ck("mmap FIXED length 1 returns requested address",v==(long)PTR(p+P),v);
    if (v==(long)PTR(p+P)) ck("mmap FIXED replaces whole rounded page with zero",all(p+P,P,0),0);
    ck("mmap fixed guard pages unchanged",all(p,P,0x11)&&all(p+2*P,P,0x33),0);

    // Mmap.lean mmapErrnos: EINVAL for zero len/alignment, EBADF unknown fd.
    v=map(0,0,RW,ANON,(ul)-1,0);
    ck("mmap zero length: EINVAL",v==-EINVAL,v);
    if(success(v)) unmap((ul)v,P);
    v=map(PTR(p)+1,P,RW,ANON|MAP_FIXED,(ul)-1,0);
    ck("mmap unaligned FIXED: EINVAL",v==-EINVAL,v);
    v=map(0,P,RW,0,(ul)-1,0);
    ck("mmap missing shared/private flag and invalid fd: EBADF",v==-EBADF,v);
    if(success(v)) unmap((ul)v,P);
    v=map(0,P,PROT_READ,MAP_PRIVATE,(ul)-1,0);
    ck("mmap invalid fd: EBADF",v==-EBADF,v);
    if(success(v)) unmap((ul)v,P);
    v=map(0,P,RW,ANON,(ul)-1,1);
    ck("mmap unaligned file offset: EINVAL",v==-EINVAL,v);
    if(success(v)) unmap((ul)v,P);
    ck("mmap errors leave guard pages unchanged",all(p,P,0x11)&&all(p+2*P,P,0x33),0);
    unmap(PTR(p),3*P);

    // Mmap.lean privateBacking: fdArg uses lower 32 bits; file offset and access.
    if (fr<0) { skip("mmap file cases","local file unavailable",0); return; }
    v=map(0,P,PROT_READ,MAP_PRIVATE,(ul)fr|HI,P);
    ck("mmap private read-only fd|HI, offset P: success",success(v)&&((ul)v%P==0),v);
    if(success(v)) {
        ck("mmap file second-page content",all((byte *)(ul)v,P,0x72),0);
        unmap((ul)v,P);
    }
    v=map(0,P,RW,MAP_PRIVATE,(ul)fr,0);
    ck("mmap private COW from read-only fd: success",success(v),v);
    if(success(v)) {
        byte *q=(byte *)(ul)v;
        ck("mmap COW initial bytes",all(q,P,0x61),0);
        memset(q,0x44,P);
        ck("private mapping contains replacement",all(q,P,0x44),0);
        byte check[P];
        ssize_t n=pread(fr,check,sizeof(check),0);
        ck("mmap COW write leaves file unchanged",n==(ssize_t)sizeof(check)&&all(check,sizeof(check),0x61),n);
        unmap((ul)v,P);
    }
    // Mmap.lean mmapErrnos EACCES, EOPNOTSUPP and ENODEV.
    v=map(0,P,RW,MAP_SHARED,(ul)fr,0);
    ck("mmap writable shared read-only fd: EACCES",v==-EACCES,v);
    if(success(v)) unmap((ul)v,P);
    v=map(0,P,PROT_READ,MAP_SHARED,(ul)fr,0);
    ck("mmap shared read-only: success",success(v),v);
    if(success(v)) {
        ck("mmap shared file content",all((byte *)(ul)v,P,0x61),0);
        unmap((ul)v,P);
    }
    if(fw>=0) {
        v=map(0,P,RW,MAP_SHARED_VALIDATE|MAP_SYNC,(ul)fw,0);
        ck("mmap MAP_SYNC on ordinary file: EOPNOTSUPP",v==-EOPNOTSUPP,v);
        if(success(v)) unmap((ul)v,P);
    }
    int pp[2];
    if(pipe(pp)==0) {
        v=map(0,P,PROT_READ,MAP_PRIVATE,(ul)pp[0],0);
        ck("mmap pipe: ENODEV",v==-ENODEV,v);
        if(success(v)) unmap((ul)v,P);
        close(pp[0]); close(pp[1]);
    }
}

static void unmaps(void) {
    byte *p=anon_pages(3*P);
    if(!p) return;
    memset(p,0x11,P); memset(p+P,0x22,P); memset(p+2*P,0x33,P);
    // Munmap.lean munmapRow: success removes pageRound len, leaves outside untouched.
    long v=unmap(PTR(p+P),1);
    ck("munmap length 1: 0",v==0,v);
    if(v==0) {
        hole(PTR(p+P),"munmap rounded page absent (NOREPLACE)");
        v=unmap(PTR(p+P),P);
        ck("munmap unmapped page: 0",v==0,v);
    }
    ck("munmap outside guards unchanged",all(p,P,0x11)&&all(p+2*P,P,0x33),0);
    // Munmap.lean munmapErrnos EINVAL and error keeps K.
    v=unmap(PTR(p)+1,P);
    ck("munmap unaligned: EINVAL",v==-EINVAL,v);
    v=unmap(PTR(p),0);
    ck("munmap zero length: EINVAL",v==-EINVAL,v);
    ck("munmap errors leave pages unchanged",all(p,P,0x11)&&all(p+2*P,P,0x33),0);
    unmap(PTR(p),3*P);
    skip("munmap ENOMEM/EINTR/EPERM","no VMA exhaustion, lock contention or sealed mappings",0);
}

static void protections(void) {
    byte *p=anon_pages(3*P);
    if(!p) return;
    memset(p,0x11,P); memset(p+P,0x22,P); memset(p+2*P,0x33,P);
    // Mprotect.lean mprotectRow: 0 and reprotect; memory preserved.
    long v=protect(PTR(p+P),1,PROT_READ);
    ck("mprotect middle length 1 read-only: 0",v==0,v);
    ck("mprotect read-only content and guards unchanged",
       all(p,P,0x11)&&all(p+P,P,0x22)&&all(p+2*P,P,0x33),0);
    v=protect(PTR(p+P),P,RW);
    ck("mprotect middle read-write: 0",v==0,v);
    if(v==0) memset(p+P,0x22,P);
    v=protect(PTR(p),0,PROT_NONE);
    ck("mprotect zero len: 0",v==0,v);
    // Never read a page whose protection could have been changed on a failed call.
    v=protect(PTR(p)+1,P,PROT_READ);
    ck("mprotect unaligned: EINVAL",v==-EINVAL,v);
    v=protect(PTR(p),P,0x80000000UL);
    ck("mprotect invalid protection bits: EINVAL",v==-EINVAL,v);
    long removed=unmap(PTR(p+P),P);
    ck("hole setup",removed==0,removed);
    if(removed!=0) return;
    // Mprotect.lean error permits each address unchanged or reprotected.
    v=protect(PTR(p),3*P,PROT_READ);
    ck("mprotect spanning hole: ENOMEM",v==-ENOMEM,v);
    long a=protect(PTR(p),P,RW), b=protect(PTR(p+2*P),P,RW);
    ck("restore mapped pages",a==0&&b==0,a?a:b);
    if(a==0&&b==0) ck("mprotect partial error preserves stored bytes in mapped pages",
                      all(p,P,0x11)&&all(p+2*P,P,0x33),0);
    hole(PTR(p+P),"mprotect spanning hole leaves it unmapped");
    unmap(PTR(p),3*P);
    if(fr<0) return;
    // Mprotect.lean EACCES and fileReadOnly->fileCopyOnWrite on private success.
    v=map(0,P,PROT_READ,MAP_SHARED,(ul)fr,0);
    if(success(v)) {
        ul q=(ul)v;
        long e=protect(q,P,RW);
        ck("mprotect shared read-only file to writable: EACCES",e==-EACCES,e);
        ck("mprotect EACCES content unchanged",all((byte *)q,P,0x61),0);
        unmap(q,P);
    }
    v=map(0,P,PROT_READ,MAP_PRIVATE,(ul)fr,0);
    if(success(v)) {
        ul q=(ul)v;
        long e=protect(q,P,RW);
        ck("mprotect private read-only file to COW: 0",e==0,e);
        if(e==0) {
            ck("mprotect COW original content",all((byte *)q,P,0x61),0);
            memset((byte *)q,0x43,P);
            ck("reprotected private mapping contains replacement",all((byte *)q,P,0x43),0);
            byte b2[P];
            ssize_t n=pread(fr,b2,sizeof(b2),0);
            ck("mprotect COW file unchanged",n==(ssize_t)sizeof(b2)&&all(b2,sizeof(b2),0x61),n);
        }
        unmap(q,P);
    }
    skip("mprotect EINTR/EPERM","no mmap lock contention or sealed mappings",0);
}

static void heap(void) {
    // Brk.lean brkRow: old break on refusal, exact requested on success,
    // page-rounded growth zero; shrink removes pages.
    // No libc calls while the break differs from its initial value.
    long initial=raw(SYS_brk,0,0,0,0,0,0);
    if(initial<=0) { ck("brk query returns current positive break",0,initial); return; }
    long confirm=raw(SYS_brk,0,0,0,0,0,0);
    ul base=((ul)initial+P-1)&~(P-1);
    ul top=base+2*P;
    long grow=raw(SYS_brk,top,0,0,0,0,0);
    int zero=0, againzero=0;
    long shrink=initial, again=initial, restored=initial;
    if(grow==(long)top) {
        zero=all((byte *)base,2*P,0);
        memset((byte *)base,0x6d,2*P);
        shrink=raw(SYS_brk,(ul)initial,0,0,0,0,0);
        if(shrink==initial) {
            again=raw(SYS_brk,top,0,0,0,0,0);
            if(again==(long)top) againzero=all((byte *)base,2*P,0);
        }
        restored=raw(SYS_brk,(ul)initial,0,0,0,0,0);
    }
    ck("brk query returns current positive break",initial>0&&confirm==initial,initial);
    ck("brk grow two pages returns requested break",grow==(long)top,grow);
    if(grow==(long)top) {
        ck("brk new pages read zero",zero,zero);
        ck("brk shrink returns requested break",shrink==initial,shrink);
        if(shrink==initial) ck("brk regrow returns requested break",again==(long)top,again);
        else skip("brk regrow","shrink failed",shrink);
        if(again==(long)top) ck("brk regrown pages read zero",againzero,againzero);
        ck("brk original break restored",restored==initial,restored);
    }
    // Logging may allocate from libc's heap. Sample the current break
    // immediately before the refusal, with no libc calls between the two.
    long before_refusal=raw(SYS_brk,0,0,0,0,0,0);
    long v=raw(SYS_brk,1,0,0,0,0,0);
    ck("brk immediately before refusal",before_refusal>0,before_refusal);
    ck("brk below heap start returns old break",v==before_refusal,v);
    skip("brk EINTR","no killable mmap lock contention",0);
}

static void advice(void) {
    byte *p=anon_pages(3*P);
    if(!p) return;
    memset(p,0x11,P); memset(p+P,0x22,P); memset(p+2*P,0x33,P);
    // Madvise.lean adviceEffect: madvKeeps=[0,1,2,3,14,15].
    // Master already tests NORMAL with solely high bit; use ordinary NORMAL here.
    const int keep[]={MADV_NORMAL,MADV_RANDOM,MADV_SEQUENTIAL,MADV_WILLNEED,MADV_HUGEPAGE,MADV_NOHUGEPAGE};
    for(size_t i=0;i<sizeof(keep)/sizeof(keep[0]);i++) {
        long v=advise(PTR(p+P),1,(ul)keep[i]);
        char label[80];
        snprintf(label,sizeof(label),"madvise keep mode %d rounded len: 0",keep[i]);
        ck(label,v==0,v);
        ck("  madvise keep mode: all content unchanged",
           all(p,P,0x11)&&all(p+P,P,0x22)&&all(p+2*P,P,0x33),0);
    }
    // Madvise.lean madvFree: keeps content, optional residency/lazyFree invisible.
    long v=advise(PTR(p+P),P,MADV_FREE|HI);
    ck("madvise FREE|HI: 0",v==0,v);
    ck("madvise FREE immediate contents preserved",
       all(p,P,0x11)&&all(p+P,P,0x22)&&all(p+2*P,P,0x33),0);
    memset(p+P,0x22,P);
    // Madvise.lean madvDontneed zeroes whole rounded anonymous page, keeps guards.
    // Master already tests DONTNEED high bits; here test length rounding and partial error.
    v=advise(PTR(p+P),1,MADV_DONTNEED);
    ck("madvise DONTNEED len 1: 0",v==0,v);
    ck("madvise DONTNEED rounded middle zero, guards unchanged",
       all(p,P,0x11)&&all(p+P,P,0)&&all(p+2*P,P,0x33),0);
    v=advise(PTR(p)+1,P,MADV_DONTNEED);
    ck("madvise unaligned: EINVAL",v==-EINVAL,v);
    long removed=unmap(PTR(p+P),P);
    ck("hole setup",removed==0,removed);
    if(removed!=0) return;
    v=advise(PTR(p),3*P,MADV_DONTNEED);
    ck("madvise spanning hole: ENOMEM",v==-ENOMEM,v);
    int left=all(p,P,0), right=all(p+2*P,P,0);
    ck("madvise partial error: both mapped pages zero",left&&right,left+2*right);
    hole(PTR(p+P),"madvise leaves hole unmapped");
    unmap(PTR(p),3*P);

    // Madvise.lean FREE on private file may fail; DONTNEED file content opaque.
    if(fr>=0) {
        v=map(0,P,RW,MAP_PRIVATE,(ul)fr,0);
        if(success(v)) {
            byte *q=(byte *)(ul)v;
            memset(q,0x44,P);
            long e=advise(PTR(q),P,MADV_FREE);
            ck("madvise FREE on private file: EINVAL",e==-EINVAL,e);
            if(e!=0) ck("madvise FREE error leaves file COW content",all(q,P,0x44),0);
            e=advise(PTR(q),P,MADV_DONTNEED);
            ck("madvise DONTNEED private file: 0",e==0,e);
            if(e==0) ck("madvise DONTNEED private file reverts to original bytes",all(q,P,0x61),0);
            unmap(PTR(q),P);
        }
    }
    skip("madvise other errno/opaque advice","no hardware, guard-page, file removal or pressure probes",0);
}
static long remap(ul at, ul oldn, ul newn, ul flags, ul dest) {
    return sc(SYS_mremap,at,oldn,newn,flags,dest,0);
}
static void remaps(void) {
    // Mremap.lean mremapRow: shrink preserves first pages, tail removed,
    // in-place growth preserves prefix and zero-fills anonymous tail.
    byte *p=anon_pages(4*P);
    if(!p) return;
    memset(p,0x11,P); memset(p+P,0x22,P); memset(p+2*P,0x33,P); memset(p+3*P,0x44,P);
    long v=remap(PTR(p+P),2*P,P,0,0);
    ck("mremap shrink in place",v==(long)PTR(p+P),v);
    if(v==(long)PTR(p+P)) {
        ck("mremap shrink retains first page and guards",
           all(p,P,0x11)&&all(p+P,P,0x22)&&all(p+3*P,P,0x44),0);
        hole(PTR(p+2*P),"mremap shrink removed tail");
        v=remap(PTR(p+P),P,2*P,0,0);
        ck("mremap grow in place into own hole",v==(long)PTR(p+P),v);
        if(v==(long)PTR(p+P)) {
            ck("mremap growth prefix and new zero tail",
               all(p+P,P,0x22)&&all(p+2*P,P,0),0);
            ck("mremap growth leaves guards",all(p,P,0x11)&&all(p+3*P,P,0x44),0);
            // Mremap.lean ENOMEM no room. Guard at p+3P may have merged if same mapping.
            // Use different protection to make a distinct adjacent VMA.
            long pr=protect(PTR(p+3*P),P,PROT_READ);
            if(pr==0) {
                v=remap(PTR(p+P),2*P,3*P,0,0);
                ck("mremap expand into occupied guard, no MAYMOVE: ENOMEM",v==-ENOMEM,v);
            }
        }
    }
    // Mremap.lean EINVAL (unaligned old, unknown flags, zero new length).
    v=remap(PTR(p)+1,P,P,0,0);
    ck("mremap unaligned old: EINVAL",v==-EINVAL,v);
    v=remap(PTR(p),P,P,HI,0);
    ck("mremap unknown high flag: EINVAL",v==-EINVAL,v);
    v=remap(PTR(p),P,0,0,0);
    ck("mremap zero new length: EINVAL",v==-EINVAL,v);
    v=remap(PTR(p),P,P,MREMAP_DONTUNMAP,0);
    ck("mremap DONTUNMAP without MAYMOVE: EINVAL",v==-EINVAL,v);
    v=remap(PTR(p),P,2*P,MREMAP_MAYMOVE|MREMAP_DONTUNMAP,0);
    ck("mremap DONTUNMAP unequal lengths: EINVAL",v==-EINVAL,v);
    if(success(v)) unmap((ul)v,2*P);
    unmap(PTR(p+2*P),P);
    v=remap(PTR(p+2*P),P,2*P,MREMAP_MAYMOVE,0);
    ck("mremap unmapped old range: EFAULT",v==-EFAULT,v);
    if(success(v)) unmap((ul)v,2*P);
    unmap(PTR(p),4*P);

    // Mremap.lean without MAYMOVE: return old address with top byte removed.
    p=anon_pages(P);
    if(p) {
        memset(p,0x63,P);
        v=remap(PTR(p)|(0x13UL<<56),P,P,0,0);
        ck("mremap tagged old, no move: untagged address",v==(long)PTR(p),v);
        if(v==(long)PTR(p)) ck("mremap tagged old preserves content",all(p,P,0x63),0);
        unmap(PTR(p),P);
    }

    // Mremap.lean FIXED/MAYMOVE success moves contents at exact address.
    // Source and destination are our own nonoverlapping pages in one reservation.
    p=anon_pages(5*P);
    if(!p) return;
    memset(p,0x11,P); memset(p+P,0x25,P); memset(p+2*P,0x33,P);
    memset(p+3*P,0x45,P); memset(p+4*P,0x55,P);
    v=remap(PTR(p+P),P,P,MREMAP_MAYMOVE|MREMAP_FIXED,PTR(p+3*P));
    ck("mremap FIXED move to own destination",v==(long)PTR(p+3*P),v);
    if(v==(long)PTR(p+3*P)) {
        ck("mremap FIXED destination is old content",all(p+3*P,P,0x25),0);
        hole(PTR(p+P),"mremap FIXED removes source");
        ck("mremap FIXED guards unchanged",all(p,P,0x11)&&all(p+2*P,P,0x33)&&all(p+4*P,P,0x55),0);
    }
    unmap(PTR(p),5*P);

    // Mremap.lean DONTUNMAP: old private anonymous mapping remains, zero content.
    p=anon_pages(3*P);
    if(!p) return;
    memset(p,0x11,P); memset(p+P,0x66,P); memset(p+2*P,0x33,P);
    v=remap(PTR(p+P),P,P,MREMAP_MAYMOVE|MREMAP_DONTUNMAP,0);
    ck("mremap DONTUNMAP anonymous: aligned success",success(v)&&((ul)v%P==0),v);
    if(success(v)) {
        ck("mremap DONTUNMAP new content preserved",all((byte *)(ul)v,P,0x66),0);
        ck("mremap DONTUNMAP old content zero",all(p+P,P,0),0);
        ck("mremap DONTUNMAP outside unchanged",all(p,P,0x11)&&all(p+2*P,P,0x33),0);
        unmap((ul)v,P);
    }
    unmap(PTR(p),3*P);

    // Mremap.lean: for old pages that aren't private anonymous the row leaves the content open.
    if(fr>=0) {
        long src=map(0,P,PROT_READ,MAP_PRIVATE,(ul)fr,0);
        if(success(src)) {
            ck("mremap file source original bytes",all((byte *)(ul)src,P,0x61),0);
            long dst=remap((ul)src,P,P,MREMAP_MAYMOVE|MREMAP_DONTUNMAP,0);
            ck("mremap DONTUNMAP private file: success",success(dst),dst);
            if(success(dst)) {
                ck("mremap DONTUNMAP file new content preserved",all((byte *)(ul)dst,P,0x61),0);
                byte first=*(byte *)(ul)src;
                ck("mremap DONTUNMAP private file: old page shows the file again",all((byte *)(ul)src,P,0x61),first);
                byte sample[32];
                ssize_t n=pread(fr,sample,sizeof(sample),0);
                ck("DONTUNMAP backing file unchanged",n==(ssize_t)sizeof(sample)&&all(sample,sizeof(sample),0x61),n);
                unmap((ul)dst,P);
            }
            unmap((ul)src,P);
        }
    }
    // Mremap.lean: without a move, growth or DONTUNMAP only the first page must be recorded.
    p=anon_pages(3*P);
    if(!p) return;
    memset(p,0x11,P); memset(p+P,0x22,P); memset(p+2*P,0x33,P);
    unmap(PTR(p+P),P);
    v=remap(PTR(p),2*P,2*P,0,0);
    ck("mremap equal lengths over a gap: success",v==(long)PTR(p),v);
    hole(PTR(p+P),"mremap over a gap leaves the gap");
    ck("mremap over a gap leaves the pages",all(p,P,0x11)&&all(p+2*P,P,0x33),0);
    // Mremap.lean: an old length above 2^64 - 4096 rounds to 0.
    v=remap(PTR(p),~0UL,P,MREMAP_MAYMOVE,0);
    ck("mremap old length 2^64-1, private memory: EINVAL",v==-EINVAL,v);
    unmap(PTR(p),P); unmap(PTR(p+2*P),P);
    long sh=map(0,P,RW,MAP_SHARED|MAP_ANONYMOUS,(ul)-1,0);
    if(success(sh)) {
        memset((void *)sh,0x71,P);
        v=remap((ul)sh,~0UL,P,MREMAP_MAYMOVE,0);
        ck("mremap old length 2^64-1, shared memory: second mapping",success(v)&&v!=sh,v);
        if(success(v)&&v!=sh) {
            ck("mremap second mapping: both show the bytes",all((byte *)v,P,0x71)&&all((byte *)sh,P,0x71),0);
            unmap((ul)v,P);
        }
        unmap((ul)sh,P);
    }
    skip("mremap EINTR/EPERM","no mmap lock contention or sealed mappings",0);
}

// Mremap.lean: free pages below the stack are gaps in the old range. They stay, and the stack can still grow there.
static ul stack_bottom(void) {
    FILE *f=fopen("/proc/self/maps","r");
    char line[512];
    ul a=0,b=0;
    if(!f) return 0;
    while(fgets(line,sizeof(line),f)) if(strstr(line,"[stack]")) sscanf(line,"%lx-%lx",&a,&b);
    fclose(f);
    return a;
}
static void grow_stack(ul s, const char *label) {
    volatile byte *q=(volatile byte *)(s-(1UL<<20));
    q[0]=1;
    ul now=stack_bottom();
    ck(label,now!=0&&now<=s-(1UL<<20),(long)(s-now));
}
static void below_shrink(void) {
    ul s=stack_bottom(),len=4UL<<20,at=s-len;
    if(!s||map(at,P,RW,ANON|MAP_FIXED_NOREPLACE,(ul)-1,0)!=(long)at) { skip("mremap below the stack","no page there",0); return; }
    long v=remap(at,len,P,0,0);
    ck("mremap shrink over free stack pages: success",v==(long)at,v);
    grow_stack(s,"mremap shrink: the stack still grows there");
}
static void below_fixed(void) {
    ul s=stack_bottom(),len=4UL<<20,at=s-len;
    if(!s||map(at,P,RW,ANON|MAP_FIXED_NOREPLACE,(ul)-1,0)!=(long)at) { skip("mremap below the stack","no page there",0); return; }
    *(byte *)at=0x5a;
    byte *d=anon_pages(len/P*P);
    if(!d) return;
    memset(d,0x64,len);
    long v=remap(at,len,len,MREMAP_MAYMOVE|MREMAP_FIXED,PTR(d));
    ck("mremap FIXED over free stack pages: success",v==(long)PTR(d),v);
    ck("mremap FIXED: under a free stack page the new place stays",d[0]==0x5a&&all(d+P,len-P,0x64),d[len-P]);
    grow_stack(s,"mremap FIXED: the stack still grows there");
}

// Mremap.lean: without MREMAP_FIXED no page of the new range was mapped before, except in the old range.
static char maps[1<<16];
static ul from[512],to[512];
static int areas;
static void snapshot(void) {
    int fd=open("/proc/self/maps",O_RDONLY);
    size_t n=0;
    ssize_t r;
    areas=0;
    if(fd<0) return;
    while(n<sizeof(maps)-1&&(r=read(fd,maps+n,sizeof(maps)-1-n))>0) n+=(size_t)r;
    close(fd);
    maps[n]=0;
    for(char *l=maps; *l&&areas<512; ) {
        if(sscanf(l,"%lx-%lx",&from[areas],&to[areas])==2) areas++;
        char *e=strchr(l,'\n');
        if(!e) break;
        l=e+1;
    }
}
// 1: free before, 0: something was mapped, -1: no snapshot
static int was_free(ul at, ul n, ul old, ul oldn) {
    if(areas<4) return -1;
    for(ul x=at; x<at+n; x+=P) {
        if(x>=old&&x<old+oldn) continue;
        for(int k=0;k<areas;k++) if(x>=from[k]&&x<to[k]) return 0;
    }
    return 1;
}
static void places(void) {
    byte *p=anon_pages(6*P);
    if(!p) return;
    memset(p,0x11,6*P);
    unmap(PTR(p+2*P),P);
    // p, p+P mapped; p+2P free; p+3P .. p+5P mapped
    snapshot();
    ck("snapshot sees the pages and the hole",was_free(PTR(p+2*P),P,0,0)==1&&was_free(PTR(p+3*P),P,0,0)==0,areas);
    long v=remap(PTR(p),2*P,2*P,MREMAP_MAYMOVE,0);
    ck("mremap place, equal lengths: the old address",v==(long)PTR(p),v);
    v=remap(PTR(p+P),P,2*P,0,0);
    ck("mremap place, grows in place: was free",v==(long)PTR(p+P)&&was_free((ul)v,2*P,PTR(p+P),P)==1,v);
    snapshot();
    v=remap(PTR(p+P),2*P,3*P,0,0);
    ck("mremap place, neighbour mapped, no MAYMOVE: ENOMEM",v==-ENOMEM,v);
    v=remap(PTR(p+P),2*P,3*P,MREMAP_MAYMOVE,0);
    ck("mremap place, neighbour mapped, moves: was free",success(v)&&v!=(long)PTR(p+P)&&was_free((ul)v,3*P,PTR(p+P),2*P)==1,v);
    ck("mremap place, moves: the neighbour stays",all(p+3*P,3*P,0x11),0);
    if(success(v)) {
        ul q=(ul)v;
        snapshot();
        v=remap(q,3*P,P,MREMAP_MAYMOVE,0);
        ck("mremap place, shrinks: the old address",v==(long)q,v);
        snapshot();
        v=remap(q,P,P,MREMAP_MAYMOVE|MREMAP_DONTUNMAP,PTR(p+3*P));
        ck("mremap place, DONTUNMAP wishes a mapped page: another, free one",success(v)&&v!=(long)PTR(p+3*P)&&was_free((ul)v,P,0,0)==1,v);
        ck("mremap place, DONTUNMAP: the wished page stays",all(p+3*P,3*P,0x11),0);
        if(success(v)) unmap((ul)v,P);
        snapshot();
        v=remap(q,P,P,MREMAP_MAYMOVE|MREMAP_DONTUNMAP,PTR(p+P));
        ck("mremap place, DONTUNMAP wishes a free page: was free",success(v)&&was_free((ul)v,P,0,0)==1,v);
        ck("mremap place, DONTUNMAP wishes a free page: it is taken",v==(long)PTR(p+P),v);
    }
    long sh=map(0,P,RW,MAP_SHARED|MAP_ANONYMOUS,(ul)-1,0);
    if(success(sh)) {
        snapshot();
        v=remap((ul)sh,0,P,MREMAP_MAYMOVE,0);
        ck("mremap place, old length 0: was free",success(v)&&was_free((ul)v,P,0,0)==1,v);
    }
}

static void limited(void) {
    struct rlimit original, lim;
    if(getrlimit(RLIMIT_AS,&original)<0) { skip("mmap ENOMEM","getrlimit refused",-errno); return; }
    lim=original;
    lim.rlim_cur=1;
    if(setrlimit(RLIMIT_AS,&lim)<0) { skip("mmap ENOMEM","setrlimit refused",-errno); return; }
    // Mmap.lean mmapErrnos ENOMEM under own soft address-space limit.
    long v=raw(SYS_mmap,0,P,RW,ANON,(ul)-1,0);
    if(success(v)) raw(SYS_munmap,(ul)v,P,0,0,0,0);
    int restored=setrlimit(RLIMIT_AS,&original);
    ck("mmap bounded own AS limit: ENOMEM",v==-ENOMEM,v);
    if(restored<0) { skip("restore AS limit","refused",-errno); return; }

    // Fd.lean mlockallErrnos includes EINVAL, ENOMEM, EPERM;
    // mlockallK reads low 32-bit flags.
    if(getrlimit(RLIMIT_MEMLOCK,&original)<0) { skip("mlockall","getrlimit refused",-errno); return; }
    lim=original;
    lim.rlim_cur=0;
    if(setrlimit(RLIMIT_MEMLOCK,&lim)<0) { skip("mlockall","soft limit refused",-errno); return; }
    v=sc(SYS_mlockall,MCL_CURRENT|MCL_FUTURE,0,0,0,0,0);
    ck("mlockall soft limit zero: EPERM",v==-EPERM,v);
    if(v==0) return; // Never continue allocation when all memory is locked.
    lim.rlim_cur=original.rlim_cur<2*P?original.rlim_cur:2*P;
    if(lim.rlim_cur<P || setrlimit(RLIMIT_MEMLOCK,&lim)<0) {
        skip("mlockall small positive limit","unavailable",0); return;
    }
    v=sc(SYS_mlockall,0x80000000UL,0,0,0,0,0);
    ck("mlockall invalid flags: EINVAL",v==-EINVAL,v);
    v=sc(SYS_mlockall,MCL_CURRENT|MCL_FUTURE,0,0,0,0,0);
    ck("mlockall CURRENT|FUTURE under small limit: ENOMEM",v==-ENOMEM,v);
    if(v==0) return;
    // Mmap.lean mmapErrnos EAGAIN: MAP_LOCKED beyond small own lock limit.
    v=map(0,3*P,RW,ANON|MAP_LOCKED,(ul)-1,0);
    ck("mmap MAP_LOCKED beyond memlock: EAGAIN",v==-EAGAIN,v);
    if(success(v)) unmap((ul)v,3*P);
    v=sc(SYS_mlockall,MCL_FUTURE|HI,0,0,0,0,0);
    ck("mlockall FUTURE|HI: 0",v==0,v);
    // Child exit releases locked pages and the future-lock setting.
}

static void setup_file(void) {
    char path[]="space_XXXXXX";
    fw=mkstemp(path);
    if(fw<0) { skip("local file setup","mkstemp refused",-errno); return; }
    byte buf[2*P];
    memset(buf,0x61,P);
    memset(buf+P,0x72,P);
    if(write(fw,buf,sizeof(buf))==(ssize_t)sizeof(buf))
        fr=open(path,O_RDONLY);
    unlink(path);
    if(fr<0) { close(fw); fw=-1; skip("local file setup","write/open failed",-errno); }
}

int main(void) {
    setvbuf(stdout,NULL,_IOLBF,0);
    if(sysconf(_SC_PAGESIZE)!=P) {
        skip("space tests","host page size differs from rule",sysconf(_SC_PAGESIZE));
        return 0;
    }
    sigset_t s;
    sigemptyset(&s);
    sigaddset(&s,SIGIO); sigaddset(&s,SIGPIPE); sigaddset(&s,SIGXFSZ);
    if(sigprocmask(SIG_BLOCK,&s,NULL)<0) { skip("signal setup","refused",-errno); return 2; }
    setup_file();
    child("mmap",mappings);
    child("munmap",unmaps);
    child("mprotect",protections);
    child("brk",heap);
    child("madvise",advice);
    child("mremap",remaps);
    child("mremap places",places);
    child("mremap shrink below the stack",below_shrink);
    child("mremap FIXED below the stack",below_fixed);
    child("limits and mlockall",limited);
    if(fr>=0) close(fr);
    if(fw>=0) close(fw);
    printf("%s, %d bad\n",bad?"NOT AS EXPECTED":"all as expected",bad);
    return bad!=0;
}
