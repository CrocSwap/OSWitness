# Calls inventory (31 startup + signer steady/exit/failure + E2)

Mechanism names are (inferred): kernel source is not on GB10. Numbers were checked against `asm-generic/unistd.h`.
S = startup (A-F10, the 31). Template = the DESIGN C2 template the row should use.

| call | nr | phase | template | mechanism (inferred) | what the row must state |
|---|---|---|---|---|---|
| brk | 214 | S | mapEdit | `mm/mmap.c:SYSCALL_DEFINE1(brk)` | brk(0) returns the current break; brk(p) moves the heap VMA end to page-align(p) when it is in [start_brk, rlimit] and free; returns the new break, or the OLD break on failure (no errno). Shrinking unmaps (zero on regrow). |
| clock_gettime | 113 | S | queryOnly | `kernel/time/posix-timers.c; vDSO fallback` | Writes struct timespec (16 B) at tp; EINVAL bad clock, EFAULT bad tp. MONOTONIC non-decreasing; must agree with the vDSO time contract. |
| clone3 | 435 | S | thread | `kernel/fork.c:sys_clone3` | See C6: struct clone_args size ≥ 64 (signer 88), flags 0x3d0f00; child x0=0, SP, TLS; parent x0 = tid; *parent_tid write; E2BIG/EINVAL on a bad size/flag combination. |
| close | 57 | S | fdEdit | `fs/open.c:close_fd` | Removes fd; EBADF; EINTR/EIO possible but the fd is closed anyway (Linux). |
| epoll_create1 | 20 | S | fdCreate | `fs/eventpoll.c` | New fd (lowest free); flags only EPOLL_CLOEXEC else EINVAL; EMFILE/ENFILE/ENOMEM. |
| eventfd2 | 19 | S | fdCreate | `fs/eventfd.c` | New fd, counter = initval; flags CLOEXEC|NONBLOCK|SEMAPHORE. |
| faccessat | 48 | S | queryOnly | `fs/open.c:do_faccessat` | 0 or -errno (ENOENT, EACCES, …); no memory writes; reads the path string (read footprint up to NUL). |
| fstat | 80 | S | queryOnly | `fs/stat.c` | Writes struct stat (128 B on arm64 asm-generic) at buf; EBADF/EFAULT. |
| futex | 98 | S | thread | `kernel/futex/syscalls.c` | WAIT/WAKE semantics in C6; reads *uaddr (4 B, aligned else EINVAL). |
| getcpu | 168 | S | identity | `kernel/sys.c:getcpu` | Writes cpu and node (u32 each) if non-NULL; the value is the current CPU in the deployment's set (changes with migration). |
| getrandom | 278 | S | opaqueRead (no-fd) | `drivers/char/random.c` | Writes ≤ buflen bytes; returns count; flags GRND_NONBLOCK/RANDOM/INSECURE; EAGAIN before the crng is ready (never after boot). |
| gettid | 178 | S | identity | `kernel/sys.c` | Returns the thread id; cannot fail. |
| madvise | 233 | S | mapEdit | `mm/madvise.c` | DONTNEED zero-fills private anon pages; FREE is lazy (measured m3); the start must be page-aligned (EINVAL); ENOMEM if the range is not fully mapped. |
| mmap | 222 | S | mapEdit | `mm/mmap.c:do_mmap` | Existing row; errno list incomplete (F4); in-call fault-in (F1) n/a. |
| mprotect | 226 | S | mapEdit | `mm/mprotect.c` | Changes VMA perms on a page-aligned range; ENOMEM for an unmapped hole; EACCES for a file without write permission when adding PROT_WRITE to MAP_SHARED; splits VMAs. |
| munmap | 215 | S | mapEdit | `mm/mmap.c:do_vmi_munmap` | Removes the range from the record (holes allowed); EINVAL if unaligned or len 0; later access → SIGSEGV MAPERR. |
| openat | 56 | S | fdCreate | `fs/open.c:do_sys_openat2` | New lowest fd; reads the path; errnos many (ENOENT, EACCES, EMFILE, …); O_CLOEXEC. |
| pipe2 | 59 | S | fdCreate | `fs/pipe.c` | Writes two ints at fds; flags CLOEXEC|NONBLOCK|DIRECT. |
| prctl | 167 | S | queryOnly/K | `kernel/sys.c:prctl` | Per option: the signer uses PR_SET_NO_NEW_PRIVS, PR_SET_DUMPABLE (census), possibly PR_SET_VMA/NAME; E2 uses PR_GET_TAGGED_ADDR_CTRL (56) → returns the current mode (0 by default with TAGGED_ADDR_ABI=y). |
| prlimit64 | 261 | S | queryOnly | `kernel/sys.c` | get: writes struct rlimit64 (16 B); set needs permission. |
| read | 63 | S | opaqueRead | `fs/read_write.c:ksys_read` | Writes ≤ count bytes at buf, advances the offset; same in-call fault-in issue as write (F1), now on the WRITE side of the user buffer. |
| readlinkat | 78 | S | opaqueRead | `fs/stat.c` | Writes ≤ bufsiz bytes, no NUL; returns the length; reads the path. |
| rseq | 293 | S | K | `kernel/rseq.c:sys_rseq` | Registers the area (len 32 or ≥ AT_RSEQ_FEATURE_SIZE, aligned to AT_RSEQ_ALIGN, sig); EINVAL/EBUSY on re-registration; the kernel immediately writes cpu_id fields (inferred). |
| rt_sigaction | 134 | S | sigState | `kernel/signal.c:do_sigaction` | sigsetsize must be 8; SIGKILL/SIGSTOP → EINVAL; writes the old action at oact. |
| rt_sigprocmask | 135 | S | sigState | `kernel/signal.c:sigprocmask` | SIG_BLOCK/UNBLOCK/SETMASK; KILL/STOP are silently never blocked; writes the old set; sigsetsize 8. |
| sched_yield | 124 | S | identity | `kernel/sched/syscalls.c` | Returns 0; a silent scheduling point (migration possible). |
| set_robust_list | 99 | S | thread | `kernel/futex/syscalls.c` | len must be 24 else EINVAL; records the head. |
| set_tid_address | 96 | S | thread | `kernel/fork.c` | Records clear_child_tid; returns the tid. |
| sigaltstack | 132 | S | sigState | `kernel/signal.c:do_sigaltstack` | ss_size < MINSIGSTKSZ (kernel's own value, inferred = AT_MINSIGSTKSZ 4720) → ENOMEM; EPERM while on the altstack. |
| sysinfo | 179 | S | queryOnly | `kernel/sys.c` | Writes struct sysinfo (112 B); values unspecified. |
| write | 64 | S | writeRow | `fs/read_write.c` | Existing row: F1/F2/F3. |
| epoll_ctl | 21 | steady | fdEdit | `fs/eventpoll.c` | ADD/MOD/DEL; reads struct epoll_event (16 B on arm64: no packing). |
| epoll_pwait | 22 | steady | block/park | `fs/eventpoll.c:do_epoll_pwait` | Writes ≤ maxevents events; with sigmask temporarily replaced (sigsetsize 8); blocks: the parked-peer case (C6). |
| mlockall | 230 | steady | K | `mm/mlock.c` | MCL_CURRENT|FUTURE: pages made resident and locked (residency becomes stable; useful for C1); ENOMEM/EPERM by RLIMIT_MEMLOCK. |
| seccomp | 277 | steady | K | `kernel/seccomp.c` | SET_MODE_FILTER with TSYNC: requires NO_NEW_PRIVS or CAP_SYS_ADMIN (EACCES); installs the filter for all threads; returns 0 or the tid of a thread that cannot sync. |
| exit_group | 94 | exit | exit | `kernel/exit.c` | Never returns; Termination exited (n & 0xff). |
| writev | 66 | failure | writeRow-like | `fs/read_write.c:do_writev` | Gathers iovecs (struct iovec 16 B each; iovcnt ≤ 1024, else EINVAL); reads the iovec array + the buffers. |
| tgkill | 131 | failure | signal | `kernel/signal.c:do_tkill` | Sends sig to (tgid, tid); ESRCH/EINVAL/EPERM. abort() first unblocks SIGABRT (census), so delivery follows the disposition, not the forced-fault rule. |
| getpid | 172 | failure | identity | `kernel/sys.c` | Returns the tgid. |
| rt_sigreturn | 139 | E2 | sigreturn | `arch/arm64/kernel/signal.c:sys_rt_sigreturn` | Restores from the frame at SP; reached via the vDSO trampoline (no SA_RESTORER); bad frame → SIGSEGV. |

E2 uses: gettid, prctl(PR_GET_TAGGED_ADDR_CTRL), rt_sigaction(SIGSEGV, SA_SIGINFO, no restorer), mmap(0x3000 RW private anon), madvise(DONTNEED), mprotect(PROT_NONE), rt_sigreturn (via the vDSO trampoline), write(1, …), exit_group. Its guard-page fault is the C3/C4 path; its MIDR/ID_AA64ISAR1 reads are C3 emulation (measured m3).
