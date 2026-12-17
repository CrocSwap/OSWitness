# OSWitness design, v0 (draft for Doug's review; boss, 2026-12-15)

Status: DRAFT. No Lean exists yet. Under rule 7, nothing is implemented until Doug reviews this.
Inputs:
- Doug's decisions D1536, D1538 and D1540;
- the census (`syscall-census.tsv`, `signal-census.md`);
- the CertiFFI archive survey (`docs/armcert/certiffi-architecture-2026-12-15.md`).

## 1. Purpose and non-goals

**Purpose.** OSWitness is a general-purpose specification of what an operating-system kernel guarantees to a userland process on an AArch64 machine. It is stated over the IsaWitness machine (Sail `State`). It is generic over the chip and over the OS:
- Linux is one instance of the interface, in the same way GB10 is one instance of Arm.
- Stock Linux is the first and required instance.

**Trust model.** The contract owns an abstract kernel state `K`. That an OS instance satisfies its clauses is the trusted part, with these properties:
- each clause is an evidence-based statement about kernel behaviour, judged by review;
- kernel code is not verified; that may come later.

**Non-goals.** OSWitness never mentions:
- an idealized machine, flat memory, ownership "chosen" by a deployment, refinement or simulation;
- programs, or recordings of runs.

What CertiFFI needs is built on top of OSWitness, in CertiFFI.

## 2. Repository and dependency rules

- **Repo.** `OSWitness` is its own git repository. It depends only on IsaWitness, at a pinned commit. CertiFFI will depend on OSWitness, never the reverse.
- **Proposed checks** (rule 4: each needs Doug's yes, its cost measured and recorded in `docs/gates.tsv`; all enforcing, never advisory):
  - **G-dep:** `lake-manifest` has exactly one dependency, IsaWitness, plus its own transitive dependencies. Cost: about 0.1 s.
  - **G-vocab:** no import from `CertiFFI`; no declaration in a banned namespace or on an exact banned-identifier list (idealized-machine, flat-memory, refinement, simulation names). Exact names, not substrings: ELF *program headers* must stay legal. Cost: about 0.2 s.
  - **G-layer:** the import direction inside the repo follows the package graph of §9. Cost: about 0.2 s.
  - **G-ledger:** every clause of an OS instance has an evidence-ledger row (§8). Cost: about 0.2 s.
- **Inversion.** Inversion across the L4/L6 boundary is impossible here, because there is no L6 to import.

## 3. The machine view (adapters over IsaWitness only)

OSWitness reasons about the full Sail `State`. Every clause, though, is phrased through a few views that are derived from that state, never chosen:

| View | Definition (derived from `State`) | IsaWitness source |
|---|---|---|
| `UserRegs s` | X0–X30, SP_EL0, PC, NZCV, FP/SIMD V0–V31, FPCR/FPSR, TPIDR_EL0, TPIDRRO_EL0 | `projRegs`/UserView |
| `UserMap s` | EL0 stage-1 translation: VA ↦ (PA, EL0 perms R/W/X, memory type, AF/DBM) obtained by walking the live tables | `Translate` |
| `UserMem s va` | the byte at `va`, through `UserMap` | `Translate` + memory |
| `Entry s` | an exception taken from EL0: class, ESR, FAR, return PC | L1 exception library (`Boundary.entryReceipt`) |
| `Resume s t` | `t` is the exact successful Sail result of an `ERET` to EL0 | Sail `ERET` (from accepted premise 19) |

A **kernel event** is everything between an `Entry` and the next `Resume`, or a terminal outcome. The kernel's interior is atomic (the 12-11 decision): the contract relates the state at entry to the state at resume and never models EL1 execution.

## 4. Chip assumptions (generic interface; GB10 is one instance)

`ChipAssumptions` is a Prop interface over `State`, discharged per chip from IsaWitness L2:
- AArch64-only EL0; 4K granule; MTE, SME and SVE user state absent (v1);
- the host regime (VHE or nVHE) is a parameter;
- **heterogeneous cores.** GB10 has 10 Cortex-X925 cores (part `0xd85`) and 10 Cortex-A725 cores (part `0xd87`). A thread can migrate between core types between any two instructions. This forces the MIDR clause in C3.

## 5. The generic contract `OSContract`

```
structure OSContract where
  K        : Type                         -- abstract kernel state, owned by the contract
  Tid      : Type                         -- thread ids (thread-aware from day one)
  launch   : LaunchSpec K                 -- C7
  resumeInv: State → K → Tid → Prop       -- C0: standing invariant at every EL0 resume
  space    : AddrSpaceSpec K              -- C1
  calls    : CallTable K                  -- C2: registry of per-call rows (OS-specific numbering)
  faults   : FaultSpec K                  -- C3
  signals  : SignalSpec K                 -- C4
  provided : ProvidedCode K               -- C5: vDSO + kernel-written user pages
  threads  : ThreadSpec K Tid             -- C6
  exits    : ExitSpec K                   -- C8
  event    : State → K → Tid → EventOutcome K → Prop
     -- the whole kernel event, as the union of the clause families, classified by Entry
```

`EventOutcome K` is one of:
- `resume t k'`;
- `block k'`: the thread parks inside the kernel;
- `terminal (o : Termination)`.

**Run-level reading.** A process run alternates IsaWitness EL0 cycles with kernel events. For every run the deployment admits, there is a `K`-trajectory, starting from `launch`, under which:
- every event satisfies `event`;
- every resume satisfies `resumeInv`.

`K` is ghost state threaded through the run, not an abstraction function of `State`. This is the trusted part (atomic events).

**Frame rule (built into every clause).** A kernel event leaves unchanged every part of `UserRegs` and `UserMem` that its clause does not name.

The clause families follow, with each census finding mapped to where it lands.

### C0. Standing invariant at every EL0 resume
- PSTATE: EL = 0, SS = 0, and the BTYPE rule.
- The EL0 translation regime is well formed: TCR/SCTLR/MAIR bits relevant to EL0, E0PD1, the TLB-maintenance discipline (which justifies Sail's TLB-off model).
- Debug, PMU, SPE and BRBE are quiet **as far as the deployment requires** (§7).
- **Key derived theorem:** `resumeInv ∧ D.constraints → IsaWitness.OsMaintainedPremises`. This is the deliverable that L5 never had.

### C1. Address space
- **Derived, not chosen.** Ownership is `UserMap`: readable, writable and executable EL0 mappings, plus memory type. User RAM is Normal write-back.
- **Stable between events.** Up to hardware AF/DBM updates, `UserMap` changes only through call rows (`mmap`, `munmap`, `mprotect`, `madvise`, `brk`, `mremap`) or the launch.
- **Residency.** A resolved page fault restores the same bytes. Bytes of private anonymous memory survive swap, migration and THP collapse. `MADV_DONTNEED` zero-fills.
- **Exec integrity.** EL0-executable bytes are exactly the loaded segments, plus the vDSO, plus pages the process itself made executable through a call row.

### C2. Calls (the syscall table): modular registry
- **Generic layer.** `CallTable K` maps a call key to a `CallRow K`. A row is a relation from (args in X0–X5, `UserRegs`, `UserMap`, `UserMem`, `K`, tid) to an event outcome. It is built from a shared effect vocabulary:
  - return value in X0, or a negative errno;
  - writes confined to named user buffers;
  - `UserMap` edits;
  - `K` updates;
  - blocking or parking;
  - restart (`ERESTART*` and signal interaction).
- **Generic row templates** (so that rows are cheap to add):
  - **`opaqueRead`:** any result or error; writes only into the caller's buffer, up to the returned length; `K` gets only a fresh-descriptor update. Covers the `/proc` and `/sys` reads, `readlinkat`, `getrandom` and `/dev/urandom`.
  - **`fdCreate`:** `pipe2`, `eventfd2`, `epoll_create1`, `openat`.
  - **`identity`:** `gettid`, `getpid`, `getcpu`.
  - **`queryOnly`:** `prlimit64` get, `sysinfo`, `faccessat`, `fstat`.
  - **`mapEdit`:** `mmap`, `munmap`, `mprotect`, `madvise`, `brk`.
  - **`sigState`:** `rt_sigaction`, `rt_sigprocmask`, `sigaltstack`.
- **Linux numbering and per-call rows** live in the Linux instance. Adding a call is one module plus one ledger row, never a foundation change (D1540).
- **v1 rows, from the census:**
  - all 32 startup syscalls (D1540 item 5);
  - the steady-state and exit forms the signer uses;
  - the E2 calls.
- **Seccomp (general, not required).** `K` holds an optional filter stack. A call the filter rejects yields that filter's action (kill thread/process, errno, trap, …). Programs without seccomp are fully supported (D1540 item 2).

### C3. Faults and emulated instructions
Each entry is classified through the L1 exception library:
- **Resolved fault.** The event resumes at the same PC with user-visible state unchanged (C1 residency).
- **Emulated system-register read** (D1540 item 4). For `MRS` of `MIDR_EL1` and the `ID_AA64*` registers, the target register gets the kernel's sanitized view and PC advances by 4.
  - Because cores are heterogeneous, the `MIDR` value is the MIDR of *some* core in the deployment's CPU set, not a fixed value.
  - The `ID_*` values are system-wide sanitized constants.
- **Unresolvable fault.** It generates a synchronous signal (C4), with the signal number determined by ESR class and FSC.
- **Interrupts and preemption.** These are silent events: same PC, user-visible state preserved, possible core migration.

### C4. Signals (general, D1540 item 3)
- **`K` holds:** the disposition table (handler, flags, mask), per-thread blocked and pending sets, and per-thread alternate-stack state.
- **Generation:**
  - synchronous faults (SIGSEGV, SIGBUS, SIGILL, SIGFPE, SIGTRAP);
  - `kill`, `tgkill` and `raise` (including `abort`'s SIGABRT);
  - SIGPIPE on a write to a broken pipe;
  - SIGSYS from seccomp.
  - **Forced-fault rule:** a synchronous fault on a blocked or ignored signal resets it to the default action. This is the census's "faults are terminal in the signer" behaviour.
- **Delivery** happens at a return to user, when a deliverable signal is pending. The arm64 `rt_sigframe` is fully specified:
  - `siginfo`;
  - `ucontext`, with `uc_mcontext` (`fault_address`, X0–X30, SP, PC, PSTATE) and the `__reserved` records `fpsimd_context` and `esr_context`. SVE and ZA records are excluded in v1, matching §4.
  - Flags: `SA_SIGINFO`, `SA_ONSTACK` (alternate stack), `SA_RESTART`, `SA_NODEFER`, `SA_RESETHAND`, `SA_RESTORER`.
  - The return path goes through the restorer or the vDSO `sigreturn` trampoline.
- **`rt_sigreturn`** restores the user-visible state from the frame (with the kernel's sanity checks) and restores the mask.
- **Default actions:** terminate, terminate with core, ignore, stop, continue (D1542). Stop: `K` marks the process stopped; the event is silent (user-visible state preserved, time passes); SIGCONT resumes; an interrupted blocking call returns `EINTR` or restarts per `SA_RESTART`. ptrace stops stay excluded.

### C5. Kernel-provided user code and data (D1540 item 4)
- **The vDSO is a fixed byte image, pinned per kernel build.** It is mapped read-execute at `AT_SYSINFO_EHDR` and executed by IsaWitness as ordinary EL0 code: it is not a kernel event.
- **The vvar/data pages** are kernel-written, read-only to the user. Their contents follow a time contract:
  - a seqcount protocol;
  - `CLOCK_MONOTONIC` never decreases;
  - realtime is unspecified.

  The vDSO's fallback to a real syscall is a C2 row.
- **Other kernel-written user memory** (for example the `rseq` area) is declared as named regions with their own clauses.

### C6. Threads (thread-aware; v1 = one active thread + parked peers, D1538 and D1540 item 1)
- **General interface:**
  - each thread has its own saved `UserRegs`, signal state and TLS (TPIDR_EL0);
  - all threads share one address space;
  - `clone3` and `clone` create threads (stack, TLS, `CLONE_*` flags);
  - `exit` ends a thread; `futex` and `set_tid_address`/`set_robust_list` are rows.
- **Rely–guarantee.** From one thread's view, other threads are environment effects confined to declared-shared memory.
- **v1 parked-peer clause.** A peer thread is *parked* while it is blocked inside a kernel wait (for example `epoll_pwait`). While parked:
  - it executes no user code;
  - it writes no user memory;
  - its kernel-side effects on shared `K` are limited to its own wait state.

  A wake ends the parked status. v1 instances cover runs where every non-active thread stays parked from its creation until process exit; a wake is outside v1. This matches the signer's libuv thread. A program whose peer wakes needs the general concurrency instance (later).

### C7. Launch (exec)
The initial state after `execve` of a loaded image:
- **Mappings** from the ELF program headers (static, static-pie, and dynamic via `PT_INTERP`), plus the vDSO, the stack and the vvar pages.
- **The stack layout:** argc, argv, envp and auxv. The census lists the auxv entries glibc reads: PHDR, PHNUM, PAGESZ, PLATFORM, HWCAP, HWCAP2–4, CLKTCK, SECURE, RANDOM, SYSINFO_EHDR, MINSIGSTKSZ, ENTRY, BASE.
- **Registers:** PC = entry or the interpreter entry, SP = stack, the rest zero, TPIDR_EL0 = 0.
- **Inherited state, from the deployment:** signal mask and ignore set, rlimits, and fds 0/1/2.

**Dynamic loading.** For dynamic binaries, `ld.so`'s file reads are `opaqueRead` rows, plus a clause that the mapped library bytes are the bytes of the named files. Which files those are is a deployment input.

### C8. Exits (fully general, D1540 item 6)
```
Termination := exited (code : UInt8)                    -- exit_group / last-thread exit
             | killed (sig : Signal) (core : Bool)      -- fatal default action, incl. seccomp kill
```
The rows cover every common userland path:
- `exit_group(n)` and `exit(n)` (last thread);
- the C library's `exit` (user code, then `exit_group`) and `_exit`;
- `abort` (SIGABRT via `tgkill`, the forced default action, then `killed SIGABRT core`);
- fatal synchronous faults;
- stack-protector failure (`writev` then `abort`);
- Lean `panic` and out-of-memory (a stderr write then `exit(1)`);
- seccomp kill;
- SIGPIPE.

**Observable output (D1542)** = the `Termination` plus the ordered `write`/`writev` bytes to stdout and to stderr. Every other external effect (other fds, files, signals to others, children, network) is still specified, as a `K` effect, but is not observable in v1.

## 6. What OSWitness exports upward

- The generic interface; the Linux instance; the standard deployment instance.
- Derived theorems:
  - `resumeInv ∧ constraints → OsMaintainedPremises`;
  - address-space stability between events;
  - the event-shape lemmas per clause.

CertiFFI later maps these boundary relations into its own machine. That mapping is CertiFFI's visit-simulation theorem, not OSWitness's.

## 7. Deployment constraints (generic interface; "standard" is one instance; D1536c)

```
structure DeploymentConstraints (O : OSContract) where
  launchCfg   : LaunchConfig            -- argv/env/fd/rlimit/inherited-signal constraints, files for ld.so
  observers   : ObserverPolicy          -- tracer, perf user access, debug HW, SPE/BRBE
  placement   : PlacementPolicy         -- CPU set (may span heterogeneous cores), isolation
  memory      : MemoryPolicy            -- THP, overcommit, swap, hugepages
  envEffects  : State → State → Prop    -- external effects allowed on user-visible state (none in standard)
  maintains   : ∀ s k tid, O.resumeInv s k tid → constraints… → IsaWitness.OsMaintainedPremises s
```

- **`standard` instance:**
  - no ptrace or tracer;
  - perf user access off;
  - debug hardware, SPE and BRBE off;
  - any CPU in the declared set;
  - stock memory policy;
  - `envEffects` = none;
  - launch from a clean exec, with `env -i`-style inputs as the program declares.
- **v1 program-side conditions of `standard`** (B2 ledger notes, burn-3 dc3da89; evidence in
  `docs/syscall-census.tsv` and `docs/signal-census.md`). These are documentation the ledger cites.
  They are not Lean fields: no `DeploymentConstraints` field encodes them.
  - *The binary* (D1662). `signerSha256` pins `signer-1657-p2` (`07fea54d…bbadf`; runtime-arch m13).
    `ExecSingleThread` holds by construction for it, not by measurement:
    - libuv's initializer is a no-op through `-Wl,--wrap=initialize_libuv`, so no event loop or loop
      thread exists;
    - no Task/Promise creator is reachable in the static call graph. The graph includes every function
      whose address appears in data (`R_AARCH64_RELATIVE` targets: vtables, `std::function` managers,
      function tables) as a root; `IRELATIVE` is 0. Method fix and re-run: burn-3 (D1662 check), m13
      `cg.py` on main 0e25e01. Under the sound graph, 33 loop-dependent symbols are reached and none
      is a Task/Promise creator, `lean_uv_*`, `uv_run` or `uv__io_poll`;
    - m13 found 1 task and 0 clone/clone3 in 10 `strace -f` runs.
    Re-census on P2 (`docs/ledger-research/measure/m14-repin.md`, main 2fe1864): 1 task in 10/10 runs,
    and 27 observed syscalls, a subset of the previous pin `872a…3d3e`'s. The census files are
    regenerated. Evidence below that is marked `872a` still holds for P2: the same recipe, minus the
    libuv thread.
    - clone3 and pthread_create stay statically reachable, through the Lean task-manager path. That path
      runs only for Task objects, and no Task creator is reachable.
  - *prctl options.* Before the seal, the program calls prctl only with:
    - PR_SET_THP_DISABLE (41) or PR_SET_DUMPABLE (4): signer `prepare_process`;
    - PR_SET_NO_NEW_PRIVS (38): signer `v1_seal`;
    - PR_GET_TAGGED_ADDR_CTRL (56): target 4.

    These are the options with exact B2 rows. Any other option falls to `PrctlOther`.
    - After the seal, prctl is outside the seccomp allowlist (signal-census §6), so any prctl kills the
      process through the seccomp row.
  - *Seccomp filter* (burn-3 note on `linuxSeccomp`). `linuxOS vvar vdso fa` leaves the filter
    classifier `fa` (`linuxSeccomp`'s `filterAction`) a parameter, and no Deploy file instantiates it.
    The v1 deployment's `fa` is the installed filter `signer_v1_filter`
    (`specs/programs/v1-signer/07fea54d/source/signer_v1_filter.h`): it returns allow for every call the
    census records after the seal (`docs/syscall-census.tsv`), and the filter's own action otherwise.
    This is documentation, like the conditions above. A Lean `fa` for it is not written.
    - The direct `svc` path the census lists (row "prctl … svc with immediate x8": `__set_vma_name`,
      `prctl`). glibc's `__set_vma_name` (signer build, `0x40ac60` in
      `~/fleet/sprint/single-thread-1578/val/dis1578.txt`) issues PR_SET_VMA (`0x53564d41`, low half
      `mov x0, #0x4d41` at `0x40ace8`) only after `__tunable_get_val(28, …)` returns nonzero
      (`bl __tunable_get_val` at `0x40acdc`, then `cbz w0` at `0x40ace4` to the return path).
      - Tunable 28 is `glibc.mem.decorate_maps` (default 0, glibc `elf/dl-tunables.list`).
      - A static binary sets tunables only from `GLIBC_TUNABLES` in the environment (`__tunables_init(envp)`).
      - The `standard` launch has `env = []` (`v1LaunchCfg`, Deploy/V1.lean), so the tunable keeps its
        default and this path never runs prctl.
      - The other functions on that path (`prepare_process`, `v1_seal`) use the constant options above.
      - Measured on the census binary `signer-872a` (runtime-arch,
        `docs/ledger-research/measure/m10-setvma.md`): glibc 2.39 `__set_vma_name` at `0x40cd20`, and
        `tunable_list` entry 28 of 32 is `glibc.mem.decorate_maps` (INT_32, min 0, max 1, default 0, image
        value 0).
      - The kernel has `CONFIG_ANON_VMA_NAME=y` (`kernel/sys.c:2430`), so the empty environment, not the
        kernel, is what keeps PR_SET_VMA from running. The checkable condition is that the signer starts with
        no `GLIBC_TUNABLES` setting `glibc.mem.decorate_maps`.
  - *personality* (burn-3 dataPerms/protPerms; wording sve-byte). The launch personality is the default,
    PER_LINUX (0), with no READ_IMPLIES_EXEC (0x0400000, include/uapi/linux/personality.h:19).
    - Under READ_IMPLIES_EXEC, mmap and mprotect add PROT_EXEC to any PROT_READ request (mm/mmap.c:357,
      mm/mprotect.c:808), which contradicts protPerms and dataPerms.
    - The arm64 ELF loader never sets it: elf_read_implies_exec is 0 (include/linux/elf.h:13;
      arch/arm64/include/asm/elf.h:98-118), so fs/binfmt_elf.c:1017-1019 does not OR it in.
    - A native arm64 exec clears it: `SET_PERSONALITY` runs `current->personality &= ~READ_IMPLIES_EXEC`
      (arch/arm64/include/asm/elf.h:161-165; only the compat variant, :220-224, keeps it). So a launcher's
      `personality(READ_IMPLIES_EXEC)` or `setarch -X` cannot reach the 64-bit signer, and personality() is
      not in the census (runtime-arch).
    - The condition therefore holds for every native v1 launch; it needs no launcher check. It is pinned as
      `v1Personality` in Deploy/V1.lean anyway (redundant, harmless). `LaunchConfig` has no personality
      field: adding one is a spine change.
  - *PSTATE.SSBS = 1 at launch* (`linuxLaunch.init`, main 646dfd5; sve-byte). Two conditions:
    - the kernel's Spectre-v4 policy is not forced on. gb10's `spec_store_bypass` reads "Mitigation:
      Speculative Store Bypass disabled via prctl", which is the per-task `prctl` mode;
    - the launcher does not hold PR_SPEC_DISABLE for PR_SPEC_STORE_BYPASS, because TIF_SSBD survives exec.
    Recorded in the `linuxLaunch` ledger row.
  - *PAC IA key stays enabled* (runtime-arch, R1 ledger). The program never calls
    `prctl(PR_PAC_SET_ENABLED_KEYS)` (60). With IA disabled, `kernel_exit` skips the APIA install
    (arch/arm64/kernel/entry.S:396) and APIAKey keeps the kernel's key, so `linuxResumeInv`'s key
    equality (`ResumeKeys`) would be false. The census prctl options are 4, 38, 41 and 56.
  - *EPAN on every CPU* (reviewer-3 LOW-1). `MapWithin` in `linuxResumeInv` needs exec-only VMAs to get
    PAGE_EXECONLY, which arm64 does only with ARM64_HAS_EPAN (mm/mmap.c:73-75). Measured on gb10 cpu 0
    (A725) and cpu 18 (X925): a read of an exec-only page faults with SIGSEGV
    (`rev3-oswitness/plants/xo.c`).
  - *SSBS on every CPU* (reviewer-3 B7 M3). Every CPU of the placement implements FEAT_SSBS, so the
    kernel has `ARM64_SSBS` and a context switch keeps PSTATE.SSBS (process.c:547-563). This is
    `V1CpusHaveSsbs` in Deploy/V1.lean, which records the evidence and the caveat: on X925/A725,
    erratum 3194386 hides SSBS from EL0, so only the EL1 value or the kernel capability counts.
  - *[vdso] stays where exec put it* (sve-c, 2026-12-15; narrowed by D1654). The program never
    `mremap`s, `munmap`s or MAP_FIXED-replaces `[vdso]`.
    - `[vvar]` needs no condition. Since D1654, `provided.timeOK k` finds the vvar pages from `k`, as
      the one block of `VvarByte`s at some `base` (Vdso.lean), so a whole `[vvar]` moved by `mremap` is
      followed. Linux never splits it: `special_mapping_split` returns -EINVAL (mm/mmap.c:1405-1414,
      `.may_split` :1423, checked at mm/vma.c:507-508), so a partial munmap, mprotect or MAP_FIXED over
      it fails. VM_DONTEXPAND (mmap.c:1465) and VM_PFNMAP stop it growing. So `[vvar]` is always whole
      or absent (runtime-arch, 2026-12-15).
    - `vdsoBase`, and the sigtramp address in `HandlerEntry` (x30), are fixed to the exec-time vDSO
      (burn-3, 2026-12-15). arm64 allows `mremap` of `[vdso]` (`vdso_mremap` updates
      `mm->context.vdso`, so the kernel uses the new sigtramp), and the model would then disagree on x30.
    - `KernelRegionsVvar` is not affected: `provided.kernelRegions k` comes from `k` (main 2695f86).
    - The vDSO reads `[vvar]` PC-relative, so a program that moves either one breaks its own
      `clock_gettime`.
    - Evidence (sve-c, `docs/ledger-research/measure/b3-vvar-untouched.{md,gdb,out}`): signer-872a, run as
      the census runs it under gdb, catching every mmap/munmap/mremap. Results: 7 munmap, 0 mremap,
      11 mmap, 0 MAP_FIXED, and none meets `[vvar]` or `[vdso]`. Statically, munmap is reached only from
      mimalloc's `mi_os_prim_free` on its own allocations, mremap has no direct call path, and there is
      no MAP_FIXED.
  - *Descriptor classes.* Every descriptor the program holds refers to one of:
    - launch fds 0-2 (`LaunchConfig.openFds`): a tty, a pipe, a regular file or /dev/null;
    - a regular file on the v1 file systems: the glibc-startup files of target 5 (`/etc/ld.so.cache`, the libc,
      `locale-archive`);
    - a pipe (`pipe2`);
    - /dev/urandom;
    - a read-only procfs or sysfs file: `/proc/sys/vm/overcommit_memory`, `/proc/version_signature`,
      `/sys/kernel/mm/transparent_hugepage/enabled` (`/sys/devices/system/node/nodeN` is only probed by
      `faccessat`, ENOENT, and never opened);
    - an anon-inode eventfd or epoll object (`eventfd2`, `epoll_create1`).

    openat paths are those in the census openat rows. The census `svc` rows for openat, pipe2, eventfd2 and
    epoll_create1 (steady, not observed) have no established arguments.
- **Future instances need no change to the contract:**
  - tracing-on (`envEffects` admits tracer writes);
  - isolated-core;
  - alternative memory setups.

## 8. Evidence ledger (the trusted part)

Each Linux clause or row has a ledger entry with these fields:
- the clause id;
- the kernel version: GB10 runs `7.0.0-1019-nvidia`, and it is pinned;
- the mechanism (`file:function` in that kernel's source);
- the evidence kind: source reading, kernel selftest, targeted measurement, or Arm/ABI documentation;
- the reviewer verdict.

G-ledger enforces "no clause without an entry". Evidence never becomes a Lean premise about a recording: claims stay over executions.

## 9. Package structure (import direction strictly downward)

```
OSWitness/
  Machine/     views + boundaries over IsaWitness (UserRegs, UserMap, Entry, Resume)   ← IsaWitness only
  Chip/        ChipAssumptions interface; GB10 instance                                ← Machine
  Contract/    generic OSContract, effect vocabulary, row templates, Termination        ← Machine, Chip
  Deploy/      DeploymentConstraints interface; maintains theorem shape                ← Contract
  Linux/       K, Tid, LaunchSpec, Calls/<name>.lean (one per call), Signals, Faults,  ← Contract
               VDSO, Threads(parked-peer), Exits; Ledger/*.tsv
  Standard/    the standard deployment instance + `maintains` proof                    ← Deploy, Linux
```

The interfaces (`Machine`, `Contract`, `Deploy`) hold definitions only, kept separate from proofs (rule 7 thin interfaces).

## 10. Pieces to pull from the CertiFFI archive (bottom-up, by copy)

| Archive piece | Destination | Note |
|---|---|---|
| `Signals` structure + `linuxSignals` lens (`Release/DeploymentPremises12.lean`) | Linux/Signals | content of accepted premise 16 |
| `decoded`/`ERET` defs (same file) | Machine/Resume | content of premise 19 |
| `PhysicalPE`/`SavedControls` content | Chip/GB10, Deploy | premises 1, 3 |
| `CodePermissions` content | C1 exec integrity | premise 12 |
| L4-STATEMENTS row texts (52) + `Model.lean` Sail-State rows (`LinuxEl0PAInj`, `LinuxDescDisjoint`, `LinuxEl0LE`, …) | ledger seeds + C0/C1 | **rephrased**, never copied as IM-typed |
| `*14` cycle-prelude kits | **IsaWitness** (L1), not here | dedup first |

## 11. Open questions for Doug

- **Q1 (DECIDED D1541: ghost state).** `K` as ghost state. §5 proposes `K` as ghost state with "∃ `K`-trajectory" at run level. The alternative is an abstraction function `State → K` over kernel memory, which would require modelling kernel data structures. Ghost state is recommended.
- **Q2 (DECIDED D1542).** v1 covers all private mappings (anonymous, file-backed read-only, file-backed copy-on-write) plus the vDSO and its data page. `MAP_SHARED` file mappings, shm/memfd and device mappings come later; the mapping-kind field keeps that an extension.
- **Q3 (DECIDED D1542).** Stop/continue is in v1 (see C4).
- **Q4 (DECIDED D1542).** Observable = termination + stdout bytes + stderr bytes (see C8).
- **Q5 (DECIDED D1542).** The kernel version is a parameter of the Linux instance; version-dependent facts (vDSO bytes as a launch input, signal-frame records, emulated ID values, rseq/madvise details) are fields. The v1 ledger pins `7.0.0-1019-nvidia`; further versions are added as ledger diffs.
- **Checks (DECIDED D1542).** The four checks of §2 are approved. Each cost is measured when built and recorded in `docs/gates.tsv`, and the per-land total reported to Doug.

## 12. First increment (per rule 6, ≤ 6 h; estimates come from an interface inventory, not projection)

1. Create the repo skeleton with the IsaWitness pin and the four checks, measured and added to `gates.tsv` (after Doug's yes).
2. Write the `Machine` views and boundaries, as definitions only.
3. Write the `Contract` interface types and the effect vocabulary, as definitions only, and compile them against two real rows (`write`, `mmap`) as an interface-first check.
4. Get an independent adversarial review of the interface against this document and the census.

A full-path estimate follows that inventory.

## 13. Amendments from review (Doug D1547: "Accept F1-F11"; source: burn-3 FLAGS.md on 07d331d)

These amend the sections named. Where an amendment conflicts with earlier text, the amendment wins.

- **A-F1 (C1 ownership).** Ownership is the process's region set (VMAs), held in ghost `K` and changed only by launch and the map-edit rows. `UserMap` is the derived view of *present* mappings, and an invariant relates it to the region set. Non-resident bytes are ghost `stored : K → VA → Option Byte`, and content is `userMem <|> stored` (sve-v's D2, presented with F1). Residency is stated against `stored`. A resolved fault vs SIGSEGV is decided by region membership.
- **A-F2 (frame rule, §7).** The frame rule covers `UserRegs`, `UserMem` **and `UserMap`**. External effects during EL0 execution are part of the contract. The standard deployment's `envEffects` names exactly these, each confined:
  - (a) vvar/vDSO data-page updates, following the time contract;
  - (b) hardware AF/DBM descriptor updates;
  - (c) reclaim, migration, THP collapse and NUMA PTE edits, which preserve content through `stored`;
  - (d) `MADV_FREE` lazy zeroing of the named range;
  - plus the A-F4 rseq writes.
- **A-F3 (§3 views, C7).** Additions:
  - `UserRegs` gains PSTATE.DIT and PSTATE.SSBS;
  - per-thread `K` holds the PAC keys (APIA/APIB/APDA/APDB/APGA), fresh per exec, which determine PAC/AUT results;
  - TBI0 top-byte handling and the tagged-address control (`PR_{GET,SET}_TAGGED_ADDR_CTRL`) are part of the `UserMap` and `K` semantics;
  - C7 states the launch PSTATE and the fresh keys.
- **A-F4 (C3/C4/C5 rseq).** Once rseq is registered, preemption, migration and signal delivery update the rseq area (`cpu_id_start`, `cpu_id`, `node_id`, `mm_cid`). If the interrupted PC is inside the registered critical section, PC is redirected to its abort handler. The rseq area is a named kernel-written region (C5).
- **A-F5 (§4 heterogeneous cores).** `ChipAssumptions` requires all cores in the deployment's CPU set to agree on every EL0-readable ID/cache register (CTR_EL0, DCZID_EL0, …) and on the Sail feature configuration, except MIDR, which is handled by the C3 emulation row. GB10 discharges this for X925/A725. A chip that fails it needs emulation rows instead.
- **A-F6 (C2 templates).** `opaqueRead` may also advance the file offset. `getrandom` uses a no-descriptor variant.
- **A-F7 (C6 threads).**
  - `EventOutcome.resume` names the resuming `Tid`.
  - The v0 parked-peer clause does not cover the signer: its helper thread runs user code before parking, and the main thread spins on `sched_yield` meanwhile.
  - **Thread model (DECIDED D1548: disjoint-footprint peers).** v1 covers processes in which any thread other than the active one is a *disjoint-footprint peer*:
    - a peer may run user code at any time, including before and between parks;
    - its user-memory writes are confined to its declared footprint (its stack, TLS and private structures), which is disjoint from every other thread's footprint;
    - threads communicate only through kernel calls and a declared set of synchronization locations;
    - accesses to those locations are reasoned about sequentially under one named trusted premise: DRF-SC for AArch64, Arm's published result that data-race-free programs have sequentially consistent behaviour. That premise is ledgered like a Linux clause.
  - Each thread's view treats peers' effects as environment effects confined to the synchronization locations. Interleavings across threads are expressed by `resume` naming the `Tid`.
  - Full concurrency (shared data outside the synchronization set) is a later instance.
- **A-F8 (C7 auxv).** The launch clause gives the kernel's complete auxiliary vector, including PHENT, FLAGS, UID/EUID/GID/EGID, EXECFN, RSEQ_FEATURE_SIZE, RSEQ_ALIGN. Absent entries take the getauxval default (e.g. FPUCW).
- **A-F9 (C8).** `Termination` admits external kills: the OOM killer's SIGKILL, and SIGXCPU/SIGXFSZ from rlimits. The standard deployment may exclude them only with ledger evidence. Program-level output statements after a seccomp seal use the seccomp row.
- **A-F10 (C2).** The v1 startup list is the 31 distinct calls, named explicitly in the ledger.
- **A-F11 (§5 design rule).** Every clause family ships with at least one non-vacuity negative: a user-visible outcome that no `K` admits. This is enforced in review.

- **A-F7b: DRF-SC premise shape (DECIDED D1555, Doug: "go with the premise as you described").** `DrfScAArch64` is the one trusted premise. It is stated as follows:
  1. It holds for the contract's single `SailReal` oracle, not every oracle.
  2. Races are derived from the Sail memory-access events (PA, size, access kind) of the run's steps, never chosen.
  3. It ranges over the deployment's real runs; there is no free "allowed executions" field. The trust is that the real GB10 hardware does this.
  4. The SC explanation starts from the actual initial memory and thread states, and reproduces each thread's state sequence and the observable output.
  5. Kernel events and environment effects are atomic SC steps with declared PA read/write footprints. Call rows therefore declare the user buffers they READ as well as write, and kernel accesses count toward races.
  6. The sync set is conservative: acquire/release only (LDAR/STLR, acquire-release exclusives, LSE atomics with A/L). It is widened only on evidence from the signer's measured synchronization instructions.
  7. The consuming theorem (per-thread view plus PeerWrite are sound under DRF-SC) lives in Standard, in Phase B. Its STATEMENT must exist before the interface freeze.

  The ledger cites the published Arm DRF-SC result and the exact sync instruction set.

## 14. Planned upgrade path (Doug D1556)
**Goal: prove DRF-SC from the Arm memory model, in IsaWitness, not OSWitness.**

Steps:
1. Formalize Arm's architectural (axiomatic) memory model in Lean over IsaWitness's Sail memory events.
2. Prove "race-free ⇒ SC explanation" as a theorem.
3. Replace OSWitness's `DrfScAArch64` premise with that theorem.

**What remains trusted after the swap:** only that GB10 implements Arm's architectural memory model, the same category as trusting that the hardware implements the Sail ISA.

**Why nothing downstream changes:** the A-F7b premise shape is chosen to match that theorem's statement.

**What it is also the base for:** a later full-concurrency (racy-program) instance.

**Status:** future workstream; research-scale; blocks nothing in v1.

## 15. Amendments (Doug D1558)
- **A-F7c: ghost sync declaration.** A thread may take a ghost step at any EL0 point:
  - **declare:** move a buffer from *its own* footprint into `syncLocs`;
  - **retire:** move a declared buffer back into its own footprint.

  It changes no `State`, no user-visible view and no `K` field other than the footprint/`syncLocs` bookkeeping. A thread can never declare or retire memory outside its own footprint (plus the locations it declared itself). The race-freedom condition still requires every access to a declared location to be in the sync set. This covers the signer's `pthread_create` handshake flag on main's stack.
- **Freeze check (approved D1558, rule 4).** When Doug approves the Phase A interface, a hash-lock check is added. It stores the SHA-256 of the frozen interface files (Machine, Contract, Deploy interface, the premise) and rejects any land that modifies one. Additive new modules are allowed. It enforces, with no bypass. Its cost is measured and recorded in `docs/gates.tsv` when built.
- **A-F7d: environment agent (DECIDED D1565, option a; burn-3 V3).** Background kernel effects (vvar/time-page updates, AF/DBM, reclaim/migration, `MADV_FREE` zeroing, rseq kernel-field writes) are steps of a distinguished **kernel environment agent**, not of any program thread. Conflicts between the environment agent and user accesses on kernel-written regions that are read-only to the user (the vvar/time page, rseq kernel fields) are **excluded from Race**. Those reads follow the kernel's seqlock/update protocol, and their correctness comes from the C5 time contract and rseq clauses plus their ledger evidence, not from DRF-SC. Every other conflict involving the environment agent still counts.
- **A-F7e (DECIDED D1573).** Merged: W1, where env steps "write" only bytes whose user-visible content changes; the program-supplied GhostPlan; and FootprintCallsDetermined. The DRF-SC sync set is narrowed to the **LDAR/STLR family only** (all sizes; non-exclusive, non-RMW). This matches the only published mechanised route (Watt et al., PLDI 2020) and the signer's measured handshake. Exclusives and LSE atomics are added back only with the §14 proof.
- **A-F7e (DECIDED D1573).** Merged: W1, where env steps "write" only bytes whose user-visible content changes; the program-supplied GhostPlan; and FootprintCallsDetermined. The DRF-SC sync set is narrowed to the **LDAR/STLR family only** (all sizes; non-exclusive, non-RMW). This matches the only published mechanised route (Watt et al., PLDI 2020) and the signer's measured handshake. Exclusives and LSE atomics are added back only with the §14 proof.
- **A-F12 (DECIDED D1581, Doug 2026-12-15; renumbered from A-F8, since A-F8..A-F11 are taken): single-threaded v1 premise.** The v1 trusted premise is `SeqAArch64`, generic over the chip oracle and the deployment.
  - **Scope:** any real run of a deployment under the `SingleThread` constraint. No thread is ever created; an attempt exits the program.
  - **Claim:** there is a sequence of steps that reproduces the run's user-visible state at every step, and its output. The steps are whole Sail cycles of the thread, atomic kernel events, and background kernel writes. A background write is one aligned 8-byte word, a content-preserving re-homing, or lazy zeroing.
  - **Trust:** single-PE program-order semantics (Arm ARM) plus Linux atomicity. There is no race hypothesis.
  - **`RealRun`:** an abstract execution record. The premise is its only link to hardware, and the ledger says so.
  - **DRF-SC** (`DrfScAArch64` with G1/5a/5b/5c) moves to non-spine, non-trusted `Drafts/` for v2.
  - **Signer:** made single-threaded by `--wrap=initialize_libuv` (D1578), validated on the stock kernel.
- **A-F12a (DECIDED D1583, Doug 2026-12-15): executions and `Trust`.** `DeploymentConstraints.Executes : RealRun → Prop` is a parameter, with no definition and no axiom. It means that x is an execution of D: the exec image equals D's pinned image, D's constraints hold, and the chip conforms. The trusted premise is `Trust D main := ∀ x, D.Executes x → SeqAArch64 … main x`. Nothing may give `Executes` content: a concrete deployment takes `Executes` as a parameter (`def v1Deploy (Executes : RealRun → Prop) : DeploymentConstraints O`), so `Executes := fun _ => True` (which would make `Trust` claim every record, even a fabricated one) cannot be written. Gate G-exec checks this (E1, burn-3; Doug D1589): a textual tripwire, plus a semantic check on the built modules. For every constant of type `∀ xs, DeploymentConstraints _`, `(c xs).Executes` must reduce (whnf, up to eta) to a binder in xs or to a binder's `Executes`. So untyped definitions, aliases and shadowing cannot give it content. Gates run after `lake build`.
- **A-F12b (DECIDED D1585, Doug 2026-12-15): two trusted facts.** `ExecSingleThread D main := ∀ x, D.Executes x → SingleThread main x` is a second ledgered trusted premise, next to `Trust`. `SingleThread main x` is a fact about the run: no thread other than `main` starts or has states in x (burn-3 T1). End-to-end statements take `ExecSingleThread D main → Trust D main → ∀ x, D.Executes x → P x`. PREMISES = {SeqAArch64, Trust, ExecSingleThread}. D2168/D2176: PREMISES = {ExecSingleThread, MemLink.CycleProj, MemLink.C2At, MemLink.HwISAC, MemLink.CovRange, MemLink.TrustLink}; `Trust` is derived (`Deploy/MemLink/Proof.lean`, `trust_of_link`).
