# m13: probe signer with a no-op `initialize_libuv` (D1657)

Measured on GB10, kernel 7.0.0-1019-nvidia, 2026-12-15, by runtime-arch-790c.
This is a probe only. The pinned signer (`signerSha256` = 872a…3d3e) and Deploy are unchanged, and nothing is repinned.
Build scratch: GB10 `~/fleet/sprint/rta-libuv`. Evidence: `m13/`.

## Link method

- **The recipe.** The registered build recipe (`single-thread-1578/base-src`, from D1578) was copied unchanged.
  - Its baseline run rebuilds `872a9eb97405f71839b60d9a3b239fc0da5781fde2816ed390f3442c463b3d3e` byte for byte (`m13/build-base.log`).
- **The change.** `-Wl,--wrap=initialize_libuv`.
  - The static-pie script gets one line: `initialize_libuv` is added to the existing `--wrap` list (`m13/static-pie.diff`).
  - The original wrapper `signer_v1_preinit_wrapper.c` is otherwise untouched, including `v1_worker`, the `__wrap_pthread_create` handshake and the seal.
- **Why `--wrap` works although the symbol is hidden.** `lean_initialize_runtime_module` (in `init_module.cpp.o`) references `initialize_libuv`, which is defined in `libuv.cpp.o`. That reference is undefined at link time, so `--wrap` redirects it.
  - Check: neither probe links `initialize_libuv` or `__real_initialize_libuv` (`nm`). `__wrap_initialize_libuv` is the only definition.
  - The original `signer_v1_preinit_build_check.py` passes for both probes. It covers the static PIE, relocations, preinit, filter bytes, mimalloc, the warm/touch/seal/sign/handoff order and the register scrub.

Two probes:

| Probe | `__wrap_initialize_libuv` | sha256 |
|---|---|---|
| **P2** (no-op, the D1657 ask) | `{}` (`m13/wrapper-p2.diff`, 4 lines) | `07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf` |
| P1 (skip the thread only) | the five Lean 4.35 initializers (timer, tcp_socket, udp_socket, signal, loop) without the `lthread` (`m13/wrapper-p1.diff`) | `08ea8dbc693a23b9c74abe4acb5283399de6f3bd038dcd75881c66b156c83643` |

## (1) Static call graph (`m13/cg.py`, `m13/cg-signer-1657-p{1,2}.txt`)

**Method.**
- Roots: `_start`, plus every `.preinit_array` and `.init_array` entry. That is `initialize_standalone`, `prepare_process`, `mi_process_attach`, `frame_dummy`, `init_have_lse_atomics` and 2 C++ static initialisers.
- Edges, chosen to over-approximate: every `bl`, `b`, `b.cond`, `cbz` and `tbz` to a symbol, plus every `adr` and `adrp+add` that lands on a function start. Taking a function's address counts as calling it.
- Checked: 494 linked loop-dependent APIs in P2 (546 in P1). The set is every `lean_uv_*`, `uv_*`, `uv__*`, `lean::event_loop_*`, the `lean::lthread` constructor, `lean::task_manager::*`, and the Lean task/promise creators (`lean_task_spawn_core`, `lean_io_as_task`, `lean_promise_new`, `lean_task_pure`, `lean_task_map_core`, `lean_task_bind_core`). The full list is in `cg.py`.

**P2 result.** 8941 of 12224 functions are reached. 13 loop-dependent symbols are reached, and none of them needs the loop:
- `uv_strerror`, `uv__unknown_err_code`, `uv__strdup`: reached from `lean_io_get_random_bytes`' error path. These are pure string lookups and touch no loop.
- `task_manager::{wait_for, spawn_worker, resolve, enqueue_core, run_task, add_dep, deactivate_task, …}` and `lthread::lthread`: reached through `lean_mark_persistent` and `lean_dec_ref_cold → lean_del_core_other`. These branches run only on an object whose tag is Task.
  - No Task can exist: none of the 5 linked Task/Promise creators is reached.
  - The pinned signer has the same paths and the same property.
- No `lean_uv_*` function is reached: no constructor, no operation (`new`, `mk`, `connect`, `send`, `recv`, `bind`, `listen`, `accept`, `wait_readable`, `next`, `reset`), and no `uv_run` or `uv__io_poll`.

**P1 result.** 104 symbols are reached. The extra ones are the loop set-up P1 keeps (`uv_default_loop`, `uv_loop_init`, `uv_async_init`, …). They also include the finalizers that the four `initialize_libuv_*` functions register by address. Those run only when an object of their class is freed, and no constructor of such an object is reached.

## (2) Census, N = 10 each, full `strace -f` (`m13/val.tgz`)

Launch: `env -i`, argv = the path, stdin `/dev/null`, cwd `/`. These runs used the doug account.

| binary | tasks | clone / clone3 / fork | epoll calls | syscalls per run | exit | stderr |
|---|---|---|---|---|---|---|
| pinned 872a | 2 | 1 clone3 | 4 | 97-141 | 0 | empty |
| **P2** | **1** | **0** | **0** | 60-61 | 0 | empty |
| P1 | 1 | 0 | 1 (`epoll_create1`) | 69-70 | 0 | empty |

- All 10 runs of each binary agree.
- P2's syscall sequence is the pinned one minus:
  - one early `mmap`/`munmap` pair;
  - the block from `epoll_create1` to the thread's `epoll_pwait` (pipes, eventfd, `clone3`, the handshake's `sched_yield`s, the thread's rseq/robust-list/mask/NUMA probes).
- The seal is unchanged in all three: `prctl(PR_SET_NO_NEW_PRIVS) = 0`, then `seccomp(SET_MODE_FILTER, TSYNC) = 0`, then `exit_group(0)`.

## (3) Outputs

- **There is one test vector.** The signer has no input path: `n0main.c` signs one embedded vector, msg = 0..31 and sk = 1..32 (`m13/n0main.c`).
- **All match.** All 30 outputs (pinned, P1, P2 × 10) are the same 64 bytes, sha256 `741ce57c113e3fe2162d9955d979c2cd08dbc92f708139bbf0b132380a8abb8b`, the registered output.
- **The rest of the build is the same.** The Lean archive and every other link input are the hash-checked inputs of the 872a build.
- More vectors would need a different `main`. That changes `SOURCE-SHA256SUMS` and so is outside "no other change".

## (4) Hashes

- P2: `07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf`
- P1: `08ea8dbc693a23b9c74abe4acb5283399de6f3bd038dcd75881c66b156c83643`
- `m13/SHA256SUMS`

## Compared with D1578 (`single-thread-1578`, 5c1c11bc…)

D1578 also replaced `__wrap_pthread_create` with a refusal (`exit_group(3)`). D1657's P2 keeps the original `v1_worker` path, so any later thread would still be created, with a full signal mask.
- P2 is the "no other change" probe.
- 1578 adds the fail-closed guarantee that no thread can ever start.

## Soundness fix (burn-3, D1662 review)

The call graph above was **not** a sound over-approximation. It read `R_AARCH64_RELATIVE` data pointers (vtables,
`std::function` managers, function tables) only to find init-array roots, never as edges. So a function whose
address lives only in data, and that function's callees, were never explored.

`m13/cg.py` now makes every function referenced by a RELATIVE relocation a root. This is the default; `--unsound`
gives the old behaviour. Re-run on P2 = 07fea54d (`m13/cg-sound-signer-1657-p2.txt`):
- **Size.** 910 roots, 10287 functions reached; 33 loop-dependent symbols reached, up from 13.
- **The extra symbols** are teardown and callbacks: `uv_library_shutdown`, `threadpool_cleanup → uv_thread_join`,
  `uv__server_io`/`uv__accept`, `uv__work_done`, mutex/cond, close, and the task_manager internals reached through
  `std::function`'s spawn_worker lambda.
- **Still none reached:**
  - no Task/Promise creator (`lean_task_spawn*`, `lean_io_as_task`, `lean_promise_new`, `lean_io_bind_task`,
    `lean_io_map_task`, `lean_task_pure`, `lean_task_map*`, `lean_task_bind*`);
  - no `lean_uv_*`;
  - no `uv_run` or `uv__io_poll`.
- **IRELATIVE** count is 0, so there are no ifunc targets outside the graph.

This matches burn-3's independent sound run. The conclusion of §1 stands under the sound graph.
