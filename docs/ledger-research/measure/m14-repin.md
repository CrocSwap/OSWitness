# m14: v1 signer repinned to 07fea54d (D1662)

GB10, kernel 7.0.0-1019-nvidia, 2026-12-16, runtime-arch-790c.
Doug approved the repin (D1662) of P2 from m13: `07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf`.

## (1) Registered recipe, reproduced byte for byte

- The recipe is `specs/programs/v1-signer/07fea54d/source/`; its README lists the 3-file difference from 872a.
- `reproduce.sh` was run twice from the repository root into new paths: rc 0 both times, 9 s each, digest `07fea54d…badf`.
  - `relink-1.elf` is `cmp`-identical to the m13 probe binary.
  - Logs: `m14/reproduce-{1,2}.log`.
- The ELF embeds the wrapper's file name (`STT_FILE`).
  - The first attempt renamed the wrapper to the 872a file name and produced a different digest. The recipe therefore keeps `wrapper-p2.c`.

## (2) Census of 07fea54d

**Runtime**, N = 10, full `strace -f`, launched with `env -i`, argv = the path, stdin `/dev/null`, cwd `/`, as the doug account. Results are in `m14/runtime.txt`.
- All 10 runs agree: 1 task, 0 clone/clone3/fork, exit 0, stderr empty.
- stdout is 64 bytes, sha256 `741ce57c113e3fe2…`, the registered output and identical to 872a.
- Observed syscalls (27): brk clock_gettime close execve exit_group futex getrandom gettid madvise mlockall mmap mprotect
  munmap openat prctl prlimit64 read readlinkat rseq rt_sigaction rt_sigprocmask seccomp set_robust_list set_tid_address
  sigaltstack sysinfo write.
  - That is 872a's observed set minus clone3, epoll_create1, epoll_ctl, epoll_pwait, eventfd2, faccessat, getcpu, pipe2 and sched_yield.
  - futex: 1 FUTEX_WAKE, against 2 in 872a.

**Seal**, from gdb at seccomp return, reading `/proc/PID/task/*/status` (`m14/seal.txt`):
- one task;
- Threads 1, NoNewPrivs 1, Seccomp 2, Seccomp_filters 1, SigBlk `fffffffffffbfeff`;
- then the process exits normally.

**Static.** `docs/syscall-census.tsv` was regenerated for the signer rows (targets 1-3) by `m14/census5.py`.
- **Method.** It compares the two binaries under the same over-approximate call graph (`m13/cg.py`: direct branches plus code address-taking, from `_start` and the preinit/init arrays).
  - Functions reached in 872a but not in 07fea54d, compared by address so that aliases count: 188 (`m14/lost.txt`). All are on the `initialize_libuv` path or are glibc/libc++ helpers that only it used.
  - One function is gained, `__wrap_initialize_libuv`.
- **Rules.**
  - A strace row stays strace only if its call is observed in 07fea54d and its chain is not the thread or libuv path (pthread_create, lthread, start_thread, v1_worker, initialize_libuv, uv_*, event_loop, mimalloc thread init).
  - Otherwise it drops to static-reached or static-linked.
  - A static row is demoted only if its site, and every other function in its chain, is lost.
- **Results.** 190 rows unchanged, 23 strace rows reclassified, 8 static-reached rows now static-linked. Each changed row carries a `D1662 (… in 872a): …` note.
- **Caveats.**
  - `clone3`, `pthread_create`'s `mmap`/`mprotect`/`rt_sigprocmask` and `sched_yield` stay static-reached. The Lean task manager's `lthread` path (`lean_mark_persistent`, `lean_dec_ref → lean_del_core_other`) still reaches them statically. It runs only for Task objects, and none of the 5 linked Task/Promise creators is reached (m13 §1).
  - The census `where` column now names `signer-07fea54d.elf`.

## (3) D1578 superseded

`single-thread-1578` (`5c1c11bc…`, which also refused `pthread_create` with `exit_group(3)`) is superseded by 07fea54d.
It is not registered.

## Not done here

- The install path is still to come: `/usr/local/libexec/armcert/` is root-owned, and Doug must install the binary there.
- `Deploy/V1.lean` `signerSha256` is sve-v's to change (sent).

## Sound re-run (burn-3, D1662 review)

The static census was regenerated with the sound call graph (m13 §Soundness fix). Alias-expanded, 388 functions are
reached in 872a but not in 07fea54d (`m14/lost.txt`).

`docs/syscall-census.tsv` changes in 3 rows against the first regeneration:
- `epoll_pwait`: static-reached → static-linked;
- `shutdown` (`__shutdown`): static-reached → static-linked;
- the libuv `write < uv__signal_unlock` instance: static-linked → static-reached.

The last one is reachable through data-referenced libuv callbacks.

Totals against 872a: 188 rows unchanged, 23 strace rows reclassified, 10 static rows now static-linked.
