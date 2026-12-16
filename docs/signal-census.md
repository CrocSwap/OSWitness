# OSWitness v1 census: signals, threads, vDSO, auxv, TLS (2026-12-15)

This is a measurement, not a design. Companion file: `syscall-census.tsv` (the same directory).
Evidence labels: **strace/gdb** = observed in one run on GB10 (`strace -f`, plus `gdb catch syscall` with
backtraces), **static** = from disassembly, **(inferred)** = reasoned from kernel or glibc semantics and not observed.

## Subjects examined

| # | Subject | Path (GB10) | sha256 |
|---|---|---|---|
| 1 | v1 signer **07fea54d** (D1662; was 872a): static-pie, glibc 2.39 (Ubuntu 2.39-0ubuntu8.9) static, libc++ (`std::__1`), Lean 4.35 runtime + libuv (linked; `initialize_libuv` wrapped to a no-op) + mimalloc (v3 "theap" API), LLD 23 | recipe `specs/programs/v1-signer/07fea54d/source`; install path pending (root) | `07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf` (872a: `872a9eb97405f71839b60d9a3b239fc0da5781fde2816ed390f3442c463b3d3e`) |
| 2 | Lean 4.35 runtime as linked into (1). Runtime C++ sources are **not** shipped in the toolchain (`src/lean/runtime` holds only `uv`), so this comes from the linked symbols, gdb backtraces, and the import lists of the `.a` files | `~/.elan/toolchains/leanprover--lean4---v4.35.0/lib/lean/libleanrt.a`, `lib/libuv.a`, `lib/lean/libmimalloc_paranoid.a`, `lib/lean/libInit.a` | `b381268e…87be`, `c2aa8e3a…735b`, `78a5255e…cdcd`, `9f7bb386…0f6f` |
| 3 | C runtime: glibc 2.39 static (inside 1) | same as 1 | — |
| 4 | E2 = `passage-child`, 6,128 B static, entry 0x400180. Its hash matches `elfSHA` in the archived CertiFFI file `Release/Image34.lean`. | `/usr/local/libexec/armcert/passage-e2-d1307/passage-child` | `858a318387fcad8049c4215f35f71bafcc21fa6d1e46b2a9927806f0eac456d0` |
| 5 | glibc startup probes (gcc 13.3, built in `/tmp/oswc`) | `hello-static`, `hello-spie`, `hello-dyn`; `/lib/aarch64-linux-gnu/libc.so.6`, `/lib/ld-linux-aarch64.so.1` | `513e479f…`, `d2c98418…`, `df80af7c…`; libc `0f1905dc…`, ld.so `390027e5…` |

> **D1662 repin (2026-12-16).** The v1 signer is now 07fea54d, which is single-threaded. Material below that mentions
> thread 2, `v1_worker`'s mask on thread 2, `lean::lthread::imp::_main`, the 1 GiB thread stack, the `sched_yield`
> handshake, or `uv__hrtime`/`uv__io_poll` on thread 2 describes 872a only. 07fea54d observes one task, with no clone or
> clone3 (docs/ledger-research/measure/m14-repin.md). Its signal setup on the main thread is unchanged.


Not found: no separate ELF for candidate df0ef4ed, and no built C libsecp256k1 (`secp256k1_ecdsa_sign`) binary or
library within depth 6 of `~/fleet`, `~/boss-scratch`, `~/fleet-standard` or `~/fcash-binary-research`.

## 1. Synchronous signals (faults)

| Signal | Signer (1-3) | E2 (4) |
|---|---|---|
| SIGSEGV | Possible on stack overflow and on bad memory access. Handler `segv_handler` (0x2f1ae8, Lean) is installed, but see the masking note below. | **Deliberate.** `ld2 {v0.d-v1.d}[0], [x1]` at `fault_pc` 0x4001e0 faults on a PROT_NONE guard page. Observed: `SIGSEGV si_code=SEGV_ACCERR`. The handler parses `uc_mcontext.__reserved` for FPSIMD_MAGIC 0x46508001 and ESR_MAGIC 0x45535201, and sets pc += 4. |
| SIGBUS | Same handler as SIGSEGV (Lean) | Not installed |
| SIGILL | No handler. Possible only for an undefined instruction (inferred: none expected). MRS to ID registers does **not** raise SIGILL; see section 7. | No handler. `mrs midr_el1` and `mrs id_aa64isar1_el1` are executed and must be kernel-emulated. |
| SIGFPE | Not raised: AArch64 integer division does not trap, and FP exception traps are off in the initial FPCR. The signer never writes FPCR; it only clears FPSR with `msr fpsr, xzr` (inferred) | Not raised |
| SIGTRAP | `brk #0x3e8` follows each raw exit_group (`v1_setup_failure`, `v1_finish`). It is reached only if exit_group returns. | `brk #0x3e8` after exit_group in `finish4` |
| SIGSYS | **Yes, after the seal.** The seccomp filter returns SECCOMP_RET_KILL_PROCESS for any syscall or argument outside the allowlist. This kills the whole process (no handler runs). | n/a |
| SIGABRT | `abort()` paths (failure). Before the seal: tgkill self. After the seal, tgkill is not allowed, so the process is killed with SIGSYS. | n/a |

**Masking makes the fault handlers dead code in the signer (inferred, from kernel `force_sig_info_to_task`).**
`prepare_process` runs in `.preinit_array`, before any constructor or Lean init. It sets the mask to all signals
except SIGKILL and SIGSTOP. `v1_worker` does the same on thread 2, and `v1_seal` does it again. When a synchronous
fault hits a thread that blocks that signal, the kernel resets the action to SIG_DFL, unblocks the signal and
delivers it. Lean's `segv_handler` therefore never runs, and a fault kills the process. Core dumps are already off
because of `PR_SET_DUMPABLE=0`. So in the signer, `rt_sigreturn` is reachable only in principle; in practice it is
unreached (inferred).

## 2. Installed handlers (observed with gdb; kernel `struct sigaction` read at the syscall)

| Target | Signal | Handler | sa_flags | sa_mask | Installed by |
|---|---|---|---|---|---|
| 1,2 | SIGPIPE (13) | SIG_IGN | 0x10000000 SA_RESTART | — | `ssignal < lean::initialize_io` |
| 1,2 | SIGSEGV (11) | `segv_handler` | 0x08000004 SA_ONSTACK\|SA_SIGINFO | 0 | `lean::initialize_stack_overflow` (queries the old action first) |
| 1,2 | SIGBUS (7) | `segv_handler` | 0x08000004 SA_ONSTACK\|SA_SIGINFO | 0 | same |
| 1,3 | 33 (glibc SIGSETXID) | `__nptl_setxid_sighandler` | 0x18000004 SA_RESTART\|SA_ONSTACK\|SA_SIGINFO | 0 | `pthread_create` (first thread) |
| 4 | SIGSEGV (11) | `handler` 0x400190 | 0x4 SA_SIGINFO | 0 | `work4` raw svc at 0x40074c |

- No handler sets **SA_RESTORER**. On aarch64 the kernel then points LR at the vDSO `__kernel_rt_sigreturn`.
  E2 depends on this: it has no `svc` with x8=139, but strace shows `rt_sigreturn` after the handler returns.
- No SIGCANCEL (32) handler was installed in this run, and libuv installed no signal handlers (no SIGCHLD).
- `segv_handler` (static): `pthread_getattr_np`, `sysconf`, then compares the fault address against the stack guard.
  It then either calls `sigaction(sig, SIG_DFL)` and returns, or `write(2, "Stack overflow…")` and `abort()`.

## 3. sigaltstack

| Thread | Call | Size |
|---|---|---|
| main | `sigaltstack < lean::initialize_stack_overflow` | ss_size 0x4000 (16 KiB), flags 0, in mimalloc memory |
| thread 2 | `sigaltstack < lean::lthread::imp::_main` | 0x4000 |
| E2 | none (handler runs on the main stack; `prestack` pre-touches 4 pages) | — |

AT_MINSIGSTKSZ on GB10 is 0x1270 (4720 B). 16 KiB exceeds it, but a contract should state the relation.

## 4. Signal masks (rt_sigprocmask, observed)

Main thread, in order:
1. `prepare_process` (preinit): SETMASK 0xfffffffffffbfeff (all but KILL/STOP).
2. `pthread_create`: UNBLOCK {32,33}; BLOCK all (save the old mask); clone3; SETMASK restore.
3. `v1_seal`: SETMASK 0xfffffffffffbfeff (32/33 blocked again).

Thread 2: `start_thread` sets SETMASK 0xfffffffe7ffbfeff (the parent mask, inherited), then `v1_worker` sets
SETMASK 0xfffffffffffbfeff.

E2 sets no mask (empty mask; strace shows `rt_sigreturn({mask=[]})`).

## 5. Threads

- **The signer is not single-threaded.** `initialize_libuv` (Lean runtime) runs `lean::lthread` and
  `__wrap_pthread_create`, which create exactly **one** thread with `clone3`
  (flags 0x3d0f00 = VM|FS|FILES|SIGHAND|THREAD|SYSVSEM|SETTLS|PARENT_SETTID|CHILD_CLEARTID, size 88).
- The thread stack is mmap 1 GiB + 64 KiB, PROT_NONE, MAP_STACK, then mprotect RW 1 GiB, leaving a 64 KiB guard.
- The signer's `__wrap_pthread_create` spins on `sched_yield` until `v1_worker` has masked all signals in the
  child.
- Thread 2 runs the libuv event loop: `epoll_ctl` ADD of the signal pipe fd and the eventfd, then
  `epoll_pwait(3, …, 1024, …, sigsetsize=8)`. It is still blocked there at `exit_group`.
- The seccomp filter is installed with SECCOMP_FILTER_FLAG_TSYNC, so it covers thread 2.
- No Lean task-manager worker threads were started in the run. Static: `pthread_create` is reachable from Lean
  `task_manager` (inferred).
- `clone` (220), `_Fork`, `execve`, `__spawni`, `wait4` are linked. Only `clone3` was observed.
- E2 creates no threads.

## 6. Seccomp allowlist after `v1_seal` (decoded from `v1_filter` @0x549f0, 102 BPF insns)

The filter first requires arch == AUDIT_ARCH_AARCH64; otherwise it returns KILL_PROCESS. It then allows:

| syscall | Argument constraints (anything else → KILL_PROCESS) |
|---|---|
| exit_group (94) | status ≤ 255 |
| write (64) | fd == 1, 1 ≤ count ≤ 64 |
| futex (98) | uaddr 4-aligned, timeout == NULL, and one of: FUTEX_WAIT_PRIVATE with val == 2; FUTEX_WAKE_PRIVATE with val == 1; FUTEX_WAIT_BITSET_PRIVATE[\|CLOCK_REALTIME] with val3 == 0xffffffff |
| epoll_pwait (22) | epfd ≥ 0, maxevents == 1024, sigsetsize == 8 |
| mmap (222) | addr page-aligned, len ≠ 0, prot ∈ {PROT_NONE, RW}, flags ∈ {PRIVATE\|ANON, PRIVATE\|ANON\|NORESERVE}, fd == -1 (32- or 64-bit), off == 0 |
| munmap (215) | addr page-aligned, len ≠ 0 |
| mprotect (226) | addr page-aligned, len ≠ 0, prot == RW |

Consequences:
- After the seal, `rt_sigreturn`, `rt_sigaction`, `tgkill`, `clock_gettime` (as a syscall), `madvise`, `getrandom`
  and any stderr write all kill the process.
- vDSO `clock_gettime` stays legal only while the vDSO does not fall back to the syscall (inferred).

## 7. vDSO

- AT_SYSINFO_EHDR = 0xfffff7ffe000 (under gdb). Static glibc resolves `__kernel_clock_gettime`,
  `__kernel_gettimeofday` and `__kernel_clock_getres` (LINUX_2.6.39) into `_dl_vdso_*`.
- **Signer, observed:** the first 3 `clock_gettime(CLOCK_MONOTONIC)` calls (`_mi_clock_start` in mimalloc init,
  triggered from `_dl_non_dynamic_init`) run **before** vDSO setup (`_dl_vdso_clock_gettime64 == 0`), so they are
  real syscalls.
- Later calls go through the vDSO with no syscall:
  - CLOCK_MONOTONIC from libc++ `steady_clock::now` (atomic-wait backoff in `lean_obj_once_cold` / `lean_usize_once_cold`);
  - CLOCK_MONOTONIC_COARSE (6) from `uv__hrtime` in `uv_loop_init` and `uv__io_poll`, on thread 2 during the steady phase.
- The vDSO sigreturn trampoline is used implicitly by every handler (see section 2).
- E2 reads the vDSO image: it finds AT_SYSINFO_EHDR (type 0x21) in auxv, requires it page-aligned with first byte
  0x7f, and copies 8 KiB of it into its record. E2 does **not** call into the vDSO except through the sigreturn
  trampoline.

## 8. auxv

The GB10 vector (signer under gdb) carries AT_SYSINFO_EHDR, MINSIGSTKSZ, HWCAP=0xefffffff, PAGESZ=4096, CLKTCK=100,
PHDR, PHENT, PHNUM, BASE=0, FLAGS, ENTRY, UID/EUID/GID/EGID, SECURE=0, RANDOM, HWCAP2=0x801af3ff, EXECFN, PLATFORM,
RSEQ_FEATURE_SIZE=33 and RSEQ_ALIGN=64.

Read by static glibc `_dl_aux_init` (0x4380e0). The array is indexed by type and bounded by `cmp #0x33`; these are
the slots it consumes:
AT_PHDR(3), AT_PHNUM(5), AT_PAGESZ(6), AT_PLATFORM(15), AT_HWCAP(16), AT_CLKTCK(17), AT_FPUCW(18), AT_SECURE(23),
AT_RANDOM(25), AT_HWCAP2(26), AT_HWCAP3(29), AT_HWCAP4(30), AT_SYSINFO_EHDR(33), AT_MINSIGSTKSZ(51).

Other auxv readers:
- `getauxval(AT_HWCAP)` from `init_have_lse_atomics` (outline atomics, `.init_array`; observed). This is the only
  getauxval caller in the signer.
- RSEQ_FEATURE_SIZE and RSEQ_ALIGN feed rseq registration (inferred, glibc 2.39 `rseq_register_current_thread`).
- AT_RANDOM supplies the stack-protector canary and the pointer guard (inferred, glibc).
- Dynamic ld.so additionally uses AT_ENTRY, AT_BASE and AT_PHDR for rtld self-relocation and main-map setup
  (inferred from glibc 2.39 `_dl_sysdep_start`/`dl_main`; ld.so is stripped of local symbols).
- E2 walks auxv itself: it stores every (type, val) pair and uses only AT_SYSINFO_EHDR (0x21). It also requires
  argc == 1, argv[1] == NULL and envp[0] == NULL (run it with `env -i`).

## 9. TLS / TPIDR_EL0

- Signer: TPIDR_EL0 is written by userland `msr tpidr_el0, x19` in `__libc_setup_tls` (0x3ad318). This is the only
  `msr tpidr_el0` in the binary. The TLS block comes from `brk` via `_dl_early_allocate`.
- Thread 2's TP is passed through `clone3` CLONE_SETTLS (the kernel sets it).
- `__libc_arm_za_disable` reads `tpidr2_el0` (SME), and `msr tpidr2_el0, xzr` is linked (inferred: only when
  HWCAP2_SME is set).
- There are about 1,000 `mrs tpidr_el0` reads (glibc, mimalloc, Lean thread-locals).
- E2: no TLS, TPIDR_EL0 is never touched.

## 10. Other kernel-visible ISA behaviour (needed by the contract, not syscalls)

- `mrs midr_el1` is executed by glibc `init_cpu_features` in `__libc_start_main` (signer, hello-static) and by E2.
  E2 also reads `id_aa64isar1_el1`. Both are EL0 reads of EL1 ID registers, so they **trap and are emulated by the
  kernel** (HWCAP_CPUID).
- `mrs dczid_el0`, `ctr_el0`, `fpcr` and `fpsr` are EL0-accessible and not trapped.
- The signer has **0 IRELATIVE relocations**: memcpy, memset, memmove, strlen and memchr are `--wrap`ped to plain
  loops. hello-static has 5 (ifunc resolvers use dl_hwcap and MIDR).

## Unresolved / not examined

- `__nptl_setxid` and `__nptl_setxid_sighandler`: x8 is loaded from memory (`ldrsw`), so the set*id syscall number
  depends on the caller. Not called by the signer (inferred).
- The `syscall()` wrapper (x8 = w0): all call sites with a constant w0 are resolved (57, 98, 168, 178, 235, 278, 285,
  291, 425, 426, 427). Indirect callers are not enumerated.
- Reachability for the 140 svc sites labelled static-linked rests on a direct-call graph from `_start`, `main`,
  `.preinit`/`.init`/`.fini_array` and the observed functions. Indirect calls (Lean `@[extern]` IO closures, libuv
  callbacks) are not resolved, so "static-linked" means "not shown reachable", not "unreachable".
- No Lean runtime C++ source. Lean panic, OOM and stack-overflow behaviour is read from disassembly of
  `lean_panic_impl`, `lean_internal_panic` and `segv_handler`. Their branch conditions (e.g. `LEAN_ABORT_ON_PANIC`)
  are not fully decoded.
- Each failure-path syscall row is static only; none was provoked.
- glibc sources are not on GB10. glibc semantic claims marked (inferred) rely on upstream 2.39 behaviour.

## B4 coverage (sve-c-37a3, 2026-12-15): what the Linux C4 instance states

Files: `OSWitness/Linux/{SigState,Signals,SigFrame,SigReturn,Restart,SignalsFacts,SigFacts}.lean`,
`OSWitness/Linux/Calls/{Sigaction,Sigprocmask,Sigaltstack}.lean`; rows in `Linux/Ledger/signals.tsv`;
measurements `docs/ledger-research/measure/b4-frame.c`, `b4-lr.c`, `b4-frame.out`.

| Census item | Stated by | Notes |
|---|---|---|
| §4 masks (`SETMASK` all but KILL/STOP = 0xfffffffffffbfeff) | `sigprocmaskRow`, `census_full_mask` | KILL/STOP never blockable (`dispOf_mask`, `newMask`) |
| §2 handlers (`SA_ONSTACK|SA_SIGINFO`, `SIG_IGN|SA_RESTART`, no `SA_RESTORER`) | `sigactionRow`, `census_segv_flags` | flags cut to `UAPI_SA_FLAGS`; `SIG_IGN` flushes pending |
| §3 `sigaltstack` 16 KiB | `sigaltstackRow`, `census_altstack_ok` | `MINSIGSTKSZ` 5120 on arm64 |
| §1 E2 SIGSEGV handler parsing FPSIMD/ESR records | `HandlerEntry` (`SigFrame.lean`) | frame layout measured on GB10: records at 592 (FPSIMD 528), 1120 (ESR 16, when a fault code is set), SVE header 16 (VL 16), terminator; x30 = vDSO + 0xa60 |
| §1 E2 `rt_sigreturn` via the vDSO | `sigreturnWith`, `roundtrip` | **spine gap**: SvcEvent cannot route nr 139 (flag #2) |
| §1 signer faults with everything blocked | — | **spine gap**: forced delivery resets to `SIG_DFL` (flag #1; D1596 item 5 accepted) |
| restarts (`SA_RESTART` on SIGPIPE) | `restartUser` | spec for D1596 item 6; current spine allows both outcomes |
| SIGSYS from seccomp, kill/tgkill | spine `SvcEvent`; B5 `Linux/Kill.lean` | |
| Not stated | | thread in SVE state at delivery (full SVE record), frame write failure, async entries (D1596 item 2) |
