1760317 08:22:06.669263 execve("/home/doug/fleet/sprint/burn-4-scratch/modelat-capture-782b/signer-872a.elf", ["/home/doug/fleet/sprint/burn-4-scratch/modelat-capture-782b/signer-872a.elf"], 0xfffffac18d58 /* 0 vars */) = 0
1760317 08:22:06.669969 brk(NULL)       = 0xaaaadaa48000
1760317 08:22:06.670003 brk(0xaaaadaa48bc4) = 0xaaaadaa48bc4
1760317 08:22:06.670028 set_tid_address(0xaaaadaa480d0) = 1760317
1760317 08:22:06.670046 set_robust_list(0xaaaadaa480e0, 24) = 0
1760317 08:22:06.670063 rseq(0xaaaadaa48720, 0x20, 0, 0xd428bc00) = 0
1760317 08:22:06.670088 prlimit64(0, 0x3 /* RLIMIT_STACK */, NULL, {rlim_cur=8388608 /* 8192*1024 */, rlim_max=18446744073709551615 /* RLIM64_INFINITY */}) = 0
1760317 08:22:06.670160 readlinkat(-100 /* AT_FDCWD */</>, "/proc/self/exe", "/home/doug/fleet/sprint/burn-4-scratch/modelat-capture-782b/signer-872a.elf", 4096) = 75
1760317 08:22:06.670341 clock_gettime(0x1 /* CLOCK_MONOTONIC */, {tv_sec=4487117, tv_nsec=463658346}) = 0
1760317 08:22:06.670367 clock_gettime(0x1 /* CLOCK_MONOTONIC */, {tv_sec=4487117, tv_nsec=463680266}) = 0
1760317 08:22:06.670387 clock_gettime(0x1 /* CLOCK_MONOTONIC */, {tv_sec=4487117, tv_nsec=463699514}) = 0
1760317 08:22:06.670410 sysinfo({uptime=4487118, loads=[343520, 273536, 229760], totalram=130655436800, freeram=63679827968, sharedram=1212452864, bufferram=1678426112, totalswap=17179865088, freeswap=8664846336, procs=714, totalhigh=0, freehigh=0, mem_unit=1}) = 0
1760317 08:22:06.670437 openat(-100 /* AT_FDCWD */</>, "/proc/sys/vm/overcommit_memory", 0 /* O_RDONLY */) = 3</proc/sys/vm/overcommit_memory>
1760317 08:22:06.670489 read(3</proc/sys/vm/overcommit_memory>, "0\n", 32) = 2
1760317 08:22:06.670516 close(3</proc/sys/vm/overcommit_memory>) = 0
1760317 08:22:06.670538 openat(-100 /* AT_FDCWD */</>, "/sys/kernel/mm/transparent_hugepage/enabled", 0 /* O_RDONLY */) = 3</sys/kernel/mm/transparent_hugepage/enabled>
1760317 08:22:06.670584 read(3</sys/kernel/mm/transparent_hugepage/enabled>, "always [madvise] never\n", 64) = 23
1760317 08:22:06.670609 close(3</sys/kernel/mm/transparent_hugepage/enabled>) = 0
1760317 08:22:06.670636 mmap(NULL, 4456448, 0x3 /* PROT_READ|PROT_WRITE */, 0x4022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE */, -1, 0) = 0xe18f2e7c0000
1760317 08:22:06.670662 mmap(NULL, 131072, 0x3 /* PROT_READ|PROT_WRITE */, 0x4022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE */, -1, 0) = 0xe18f2f22d000
1760317 08:22:06.670681 munmap(0xe18f2f22d000, 12288) = 0
1760317 08:22:06.670703 munmap(0xe18f2f240000, 53248) = 0
1760317 08:22:06.670728 mmap(NULL, 65536, 0x3 /* PROT_READ|PROT_WRITE */, 0x4022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE */, -1, 0) = 0xe18f2f220000
1760317 08:22:06.670754 mmap(NULL, 131072, 0x3 /* PROT_READ|PROT_WRITE */, 0x4022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE */, -1, 0) = 0xe18f2f200000
1760317 08:22:06.670772 munmap(0xe18f2f210000, 65536) = 0
1760317 08:22:06.670796 mmap(NULL, 131072, 0x3 /* PROT_READ|PROT_WRITE */, 0x4022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE */, -1, 0) = 0xe18f2f1e0000
1760317 08:22:06.670815 munmap(0xe18f2f1f0000, 65536) = 0
1760317 08:22:06.670835 mmap(NULL, 131072, 0x3 /* PROT_READ|PROT_WRITE */, 0x4022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE */, -1, 0) = 0xe18f2f1c0000
1760317 08:22:06.670853 munmap(0xe18f2f1d0000, 65536) = 0
1760317 08:22:06.670873 mmap(NULL, 131072, 0x3 /* PROT_READ|PROT_WRITE */, 0x4022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE */, -1, 0) = 0xe18f2f1a0000
1760317 08:22:06.670891 munmap(0xe18f2f1b0000, 65536) = 0
1760317 08:22:06.670919 mprotect(0xe18f2f049000, 114688, 0x1 /* PROT_READ */) = 0
1760317 08:22:06.670944 mmap(NULL, 131072, 0x3 /* PROT_READ|PROT_WRITE */, 0x4022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE */, -1, 0) = 0xe18f2f180000
1760317 08:22:06.670962 munmap(0xe18f2f190000, 65536) = 0
1760317 08:22:06.670982 mmap(NULL, 131072, 0x3 /* PROT_READ|PROT_WRITE */, 0x4022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE */, -1, 0) = 0xe18f2f160000
1760317 08:22:06.671000 munmap(0xe18f2f170000, 65536) = 0
1760317 08:22:06.671022 rt_sigprocmask(0x2 /* SIG_SETMASK */, ~[9 /* KILL */ 19 /* STOP */], NULL, 8) = 0
1760317 08:22:06.671059 prctl(0x29 /* PR_SET_THP_DISABLE */, 1, 0, 0, 0) = 0
1760317 08:22:06.671080 prctl(0x4 /* PR_SET_DUMPABLE */, 0 /* SUID_DUMP_DISABLE */) = 0
1760317 08:22:06.671131 gettid()        = 1760317
1760317 08:22:06.671154 gettid()        = 1760317
1760317 08:22:06.671171 gettid()        = 1760317
1760317 08:22:06.671189 gettid()        = 1760317
1760317 08:22:06.671211 getrandom(0xffffe3db2eb0, 32, 0x1 /* GRND_NONBLOCK */) = 32
1760317 08:22:06.671267 mmap(0x2e310400000, 67108864, 0x3 /* PROT_READ|PROT_WRITE */, 0x4022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE */, -1, 0) = 0x2e310400000
1760317 08:22:06.671286 madvise(0x2e310400000, 67108864, 0xe /* MADV_HUGEPAGE */) = 0
1760317 08:22:06.671314 mmap(NULL, 65536, 0x3 /* PROT_READ|PROT_WRITE */, 0x4022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE */, -1, 0) = 0xe18f2f210000
1760317 08:22:06.671343 rt_sigaction(13 /* SIGPIPE */, 0xffffe3db2b88, 0xffffe3db2c20, 8) = 0
1760317 08:22:06.671365 sigaltstack(0xe18f2f160178, NULL) = 0
1760317 08:22:06.671421 rt_sigaction(11 /* SIGSEGV */, NULL, 0xffffe3db2cf0, 8) = 0
1760317 08:22:06.671439 rt_sigaction(11 /* SIGSEGV */, 0xffffe3db2c58, NULL, 8) = 0
1760317 08:22:06.671457 rt_sigaction(7 /* SIGBUS */, NULL, 0xffffe3db2cf0, 8) = 0
1760317 08:22:06.671474 rt_sigaction(7 /* SIGBUS */, 0xffffe3db2c58, NULL, 8) = 0
1760317 08:22:06.671500 epoll_create1(0x80000 /* EPOLL_CLOEXEC */) = 3
1760317 08:22:06.671525 openat(-100 /* AT_FDCWD */, 0xe18f2ec540e8, 0x80000 /* O_RDONLY|O_CLOEXEC */) = 4
1760317 08:22:06.671554 read(4, 0xffffe3db2a08, 255) = 43
1760317 08:22:06.671574 close(4)        = 0
1760317 08:22:06.671600 pipe2(0xffffe3db2d08, 0x80000 /* O_CLOEXEC */) = 0
1760317 08:22:06.671624 write(5, 0xffffe3db2d0f, 1) = 1
1760317 08:22:06.671644 futex(0xe18f2f0a0b28, 0x81 /* FUTEX_WAKE_PRIVATE */, 2147483647) = 0
1760317 08:22:06.671664 pipe2(0xffffe3db2d28, 0x80800 /* O_NONBLOCK|O_CLOEXEC */) = 0
1760317 08:22:06.671685 eventfd2(0, 0x80800 /* EFD_CLOEXEC|EFD_NONBLOCK */) = 8
1760317 08:22:06.671718 rt_sigaction(33 /* SIGRT_1 */, 0xffffe3db29b8, NULL, 8) = 0
1760317 08:22:06.671737 rt_sigprocmask(0x1 /* SIG_UNBLOCK */, 0xffffe3db2b58, NULL, 8) = 0
1760317 08:22:06.671756 mmap(NULL, 1073807360, 0 /* PROT_NONE */, 0x20022 /* MAP_PRIVATE|MAP_ANONYMOUS|MAP_STACK */, -1, 0) = 0xe18eee7b0000
1760317 08:22:06.671774 mprotect(0xe18eee7c0000, 1073741824, 0x3 /* PROT_READ|PROT_WRITE */) = 0
1760317 08:22:06.671795 rt_sigprocmask(0 /* SIG_BLOCK */, 0xe18f2ec624b8, 0xffffe3db2b48, 8) = 0
1760317 08:22:06.671815 clone3(0xffffe3db2a50, 88) = 1760318
1760317 08:22:06.671867 rt_sigprocmask(0x2 /* SIG_SETMASK */, 0xffffe3db2b48, NULL, 8) = 0
1760317 08:22:06.671885 sched_yield()   = 0
1760317 08:22:06.671903 sched_yield()   = 0
1760317 08:22:06.671919 sched_yield()   = 0
1760317 08:22:06.671935 sched_yield()   = 0
1760317 08:22:06.671956 sched_yield()   = 0
1760317 08:22:06.671972 sched_yield( <unfinished ...>
1760318 08:22:06.671978 rseq(0xe18f2e7bfb60, 0x20, 0, 0xd428bc00 <unfinished ...>
1760317 08:22:06.671984 <... sched_yield resumed>) = 0
1760317 08:22:06.671993 sched_yield()   = 0
1760317 08:22:06.672009 sched_yield()   = 0
1760317 08:22:06.672026 sched_yield()   = 0
1760317 08:22:06.672042 sched_yield()   = 0
1760317 08:22:06.672058 sched_yield()   = 0
1760317 08:22:06.672074 sched_yield()   = 0
1760317 08:22:06.672090 sched_yield( <unfinished ...>
1760318 08:22:06.672099 <... rseq resumed>) = 0
1760317 08:22:06.672105 <... sched_yield resumed>) = 0
1760317 08:22:06.672115 sched_yield( <unfinished ...>
1760318 08:22:06.672119 set_robust_list(0xe18f2e7bf520, 24 <unfinished ...>
1760317 08:22:06.672125 <... sched_yield resumed>) = 0
1760317 08:22:06.672134 sched_yield()   = 0
1760317 08:22:06.672150 sched_yield()   = 0
1760317 08:22:06.672167 sched_yield()   = 0
1760317 08:22:06.672183 sched_yield()   = 0
1760317 08:22:06.672199 sched_yield()   = 0
1760317 08:22:06.672216 sched_yield()   = 0
1760317 08:22:06.672232 sched_yield( <unfinished ...>
1760318 08:22:06.672236 <... set_robust_list resumed>) = 0
1760317 08:22:06.672248 <... sched_yield resumed>) = 0
1760317 08:22:06.672258 sched_yield()   = 0
1760317 08:22:06.672274 sched_yield()   = 0
1760317 08:22:06.672290 sched_yield()   = 0
1760317 08:22:06.672306 sched_yield()   = 0
1760317 08:22:06.672322 sched_yield()   = 0
1760317 08:22:06.672338 sched_yield()   = 0
1760317 08:22:06.672353 sched_yield( <unfinished ...>
1760318 08:22:06.672362 rt_sigprocmask(0x2 /* SIG_SETMASK */, 0xe18f2e7bfb30,  <unfinished ...>
1760317 08:22:06.672369 <... sched_yield resumed>) = 0
1760317 08:22:06.672379 sched_yield( <unfinished ...>
1760318 08:22:06.672383 <... rt_sigprocmask resumed>NULL, 8) = 0
1760317 08:22:06.672389 <... sched_yield resumed>) = 0
1760317 08:22:06.672398 sched_yield()   = 0
1760317 08:22:06.672414 sched_yield()   = 0
1760317 08:22:06.672430 sched_yield()   = 0
1760317 08:22:06.672446 sched_yield()   = 0
1760317 08:22:06.672461 sched_yield()   = 0
1760317 08:22:06.672477 sched_yield()   = 0
1760317 08:22:06.672493 sched_yield( <unfinished ...>
1760318 08:22:06.672499 rt_sigprocmask(0x2 /* SIG_SETMASK */, 0xe18f2e7beb40,  <unfinished ...>
1760317 08:22:06.672505 <... sched_yield resumed>) = 0
1760317 08:22:06.672515 sched_yield( <unfinished ...>
1760318 08:22:06.672520 <... rt_sigprocmask resumed>NULL, 8) = 0
1760317 08:22:06.672526 <... sched_yield resumed>) = 0
1760318 08:22:06.672540 faccessat(-100 /* AT_FDCWD */, 0xe18f2e7be940, 0x4 /* R_OK */) = -1 ENOENT (No such file or directory)
1760318 08:22:06.672588 faccessat(-100 /* AT_FDCWD */, 0xe18f2e7be940, 0x4 /* R_OK */) = -1 ENOENT (No such file or directory)
1760318 08:22:06.672611 faccessat(-100 /* AT_FDCWD */, 0xe18f2e7be940, 0x4 /* R_OK */) = -1 ENOENT (No such file or directory)
1760318 08:22:06.672633 faccessat(-100 /* AT_FDCWD */, 0xe18f2e7be940, 0x4 /* R_OK */) = -1 ENOENT (No such file or directory)
1760318 08:22:06.672654 faccessat(-100 /* AT_FDCWD */, 0xe18f2e7be940, 0x4 /* R_OK */) = -1 ENOENT (No such file or directory)
1760318 08:22:06.672675 getcpu(0xe18f2e7be9f8, 0xe18f2e7be9fc, NULL) = 0
1760318 08:22:06.672704 getrandom(0xe18f2e7be8e0, 32, 0x1 /* GRND_NONBLOCK */) = 32
1760318 08:22:06.672728 sigaltstack(0xe18f2e7beb28, NULL) = 0
1760318 08:22:06.672750 epoll_ctl(3, 0x1 /* EPOLL_CTL_ADD */, 6, 0xe18f2e7b9a08) = 0
1760318 08:22:06.672784 epoll_ctl(3, 0x1 /* EPOLL_CTL_ADD */, 8, 0xe18f2e7b9a08) = 0
1760318 08:22:06.672806 epoll_pwait(3,  <unfinished ...>
1760317 08:22:06.673527 openat(-100 /* AT_FDCWD */, 0xe18f2ec4a99d, 0x80000 /* O_RDONLY|O_CLOEXEC */) = 9
1760317 08:22:06.673560 read(9, 0x2e310459158, 8) = 8
1760317 08:22:06.673579 close(9)        = 0
1760317 08:22:06.674278 futex(0xe18f2f07d508, 0x81 /* FUTEX_WAKE_PRIVATE */, 2147483647) = 0
1760317 08:22:06.674449 rt_sigprocmask(0x2 /* SIG_SETMASK */, 0xffffe3db2bf0, NULL, 8) = 0
1760317 08:22:06.674470 mlockall(0x3 /* MCL_CURRENT|MCL_FUTURE */) = 0
1760317 08:22:06.863497 prctl(0x26 /* PR_SET_NO_NEW_PRIVS */, 1, 0, 0, 0) = 0
1760317 08:22:06.863570 seccomp(0x1 /* SECCOMP_SET_MODE_FILTER */, 0x1 /* SECCOMP_FILTER_FLAG_TSYNC */, 0xffffe3db2c18) = 0
1760317 08:22:06.864485 write(1, 0xffffe3db2d50, 64) = 64
1760317 08:22:06.864566 exit_group(0)   = ?
1760318 08:22:06.864716 <... epoll_pwait resumed> <unfinished ...>) = ?
1760318 08:22:06.967358 +++ exited with 0 +++
1760317 08:22:06.967421 +++ exited with 0 +++
