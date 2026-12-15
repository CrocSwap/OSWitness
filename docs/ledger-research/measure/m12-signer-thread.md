# m12: the signer's startup thread (D1650)

Measured on GB10, kernel 7.0.0-1019-nvidia, 2026-12-15, by runtime-arch-790c.
Binary: `signer-872a.elf`, sha256 `872a9eb97405f71839b60d9a3b239fc0da5781fde2816ed390f3442c463b3d3e`
(= `Deploy/V1.lean` `signerSha256`). It is a static-pie that links the Lean runtime (libuv 1.48.0, mimalloc).
Launch as in the capture packet: `env -i`, argv = the path only, stdin `/dev/null`, cwd `/`.
These runs used the doug account, not the guest account.
Raw files are in `m12/`.

## (1) What creates the thread, and when

Stack at the `clone3` (gdb `catch syscall 435`, `m12/gdb1.out`):

```
clone3 < __clone3_internal < __clone_internal < create_thread < pthread_create
  < __wrap_pthread_create            (signer's own wrapper, 0x130530)
  < lean::lthread::imp::imp < lean::lthread::lthread
  < initialize_libuv                 (Lean runtime, src/runtime/libuv.cpp)
  < bootstrap_standalone             (signer, 0x132658)
  < __pthread_once_slow < initialize_standalone < __libc_start_main_impl < _start
```

- **Unconditional.** `bootstrap_standalone` calls `lean_initialize_runtime_module` (`m12/bootstrap.dis`, at 0x132678).
  That function's only guard is "already initialised" (0x2ec480-0x2ec488).
  It runs the `initialize_*` chain and tail-calls `initialize_libuv` (0x2ec4c0, `m12/runtime-module.dis`).
  `initialize_libuv` has no branch before it constructs the `lthread` (0x2f344c-0x2f347c, `m12/initlibuv.dis`).
  No env variable, argument or tunable is read on this path.
- **What the thread does.** The body is `event_loop_run_loop(&global_ev)`.
  Each thread first goes through the signer's `v1_worker` (0x1304e0, `m12/wrap.dis`):
  - It calls `v1_full_mask` and fails with `v1_setup_failure` if that returns nonzero.
  - Only then does it publish a flag (`stlr`).
  - `__wrap_pthread_create` spins on `sched_yield` (svc 124) until that flag is set.
    So `pthread_create` returns only after the new thread's signal mask is full.

  The thread then:
  1. Initialises its mimalloc heap. This is the 5 `faccessat(/sys/devices/system/node/nodeN)` ENOENT calls from `_mi_prim_numa_node_count` (`m12/gdb2.out`).
  2. Adds fd 6 (a libuv pipe) and fd 8 (an eventfd) to epoll fd 3.
  3. Parks in `epoll_pwait(3, _, 1024, timeout = -1, sigmask = NULL)` (`m12/gdb4.out`).
- **When.** About 3 ms after exec. That is before `main`, before `PR_SET_NO_NEW_PRIVS`, and before the seccomp seal.
- **During the signing window.** It is parked in `epoll_pwait` throughout:
  - Stops at `__wrap_secp256k1_ecdsa_sign`, at seccomp entry and at seccomp return all show thread 2 in `epoll_pwait < uv__io_poll < uv_run < event_loop_run_loop` (`m12/gdb3.out`).
  - The seal is applied from inside the sign wrapper (`v1_seal < __wrap_secp256k1_ecdsa_sign < main`) with `SECCOMP_FILTER_FLAG_TSYNC`, so the filter also covers thread 2.
  - Thread 2's `SigBlk` at the sign breakpoint is `fffffffffffbfeff`: every signal except SIGKILL and SIGSTOP, which cannot be blocked (`m12/gdb4.out`).
  - In the 10 full traces it makes no syscall after `epoll_pwait`. It ends only when `exit_group` kills it.
  - The process never writes to fds 6, 7 or 8 (`m12/census10.txt`).

  Its wake sources are only events on those private CLOEXEC fds. With no signal deliverable and a timeout of -1, it does not run user code inside the window.

## (2) Can a configuration stop it, and at what cost

No runtime configuration stops it. `initialize_libuv` is inside the Lean runtime's own init, and nothing on that path reads env, argv or a tunable.

To remove it, the binary must change (a new `signerSha256`, a re-census, a re-pin). Options:
- **(a) Link-time wrap.** Use `-Wl,--wrap=initialize_libuv`, or provide a no-op, in the signer's link.
  - Cost: every Lean libuv API (timers, TCP/UDP, uv signals, async `IO` on the event loop) would then use an uninitialised loop. The signer must provably not reach them.
  - This is plausible for a sign-only program, but it needs a reachability check.
  - It is untested: `initialize_libuv` is hidden in the final link (`nm` shows `t`). Whether `--wrap` takes effect depends on whether `init_module.o`'s reference is still undefined at link time.
- **(b) A Lean runtime built without libuv.** Lean 4 has no supported switch for this outside its Emscripten build. It means a patched toolchain.
- **(c) Keep the thread and change the premise.** Replace `ExecSingleThread` with "one auxiliary thread exists from startup. It is parked in `epoll_pwait` with timeout -1 on private fds that are never signalled, it has every blockable signal blocked, and it is under the same TSYNC filter." This is a spine/Deploy decision (Doug), not a measurement.

## (3) Full thread census, N = 10

With full `strace -f` on every run (`m12/census.py`, `m12/census10.txt`):
- every run: 2 threads, exactly one `clone3` (flags 0x3d0f00), and no `clone`, `fork` or `vfork`;
- the child is parked before the seal in all 10 runs;
- the output is identical across runs (64 B, sha256 prefix `741ce57c113e`).

The `clone` (220) and `_Fork` entries in the census are linked but never executed in any run.
Lean's task-manager workers are created lazily and do not appear (no `Task` is spawned).
