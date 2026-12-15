# Z1: do main and the worker share exclusive/LSE/plain words after the handshake? (signer 872a, GB10)

Requested by burn-3 (final spine pass, msg 20261215T181249Z-0bad, item Z1). Evidence lane: runtime-arch-790c.
Binary: `signer-872a.elf` (sha256 in SHA256SUMS = modelat-capture-782b copy), run on GB10 7.0.0-1019-nvidia,
unprivileged, ASLR off (personality ADDR_NO_RANDOMIZE), argv = [path], env = {}, stdin = /dev/null.
Output: the 64-byte signature, identical across the two traced runs (t4, t5).

## Answer: YES, they share words. 7 byte-exact locations, every one with an LSE atomic, in the concurrent window

Under A-F7e (sync = LDAR/STLR family only), each location below has a conflicting cross-thread pair: one write,
not both sync, and neither access ordered by the clone3 handshake. So the DRF antecedent of DrfScAArch64 is
**false for the signer** on this run's footprint, unless some other synchronization keeps every such pair from
being adjacent in every SC run. Adjacency is (inferred): the analysis orders only by clone3 and the STLR/LDAR
handshake.

| Location (ASLR off) | What | Worker (after its STLR) | Main (after its LDAR saw the flag) |
|---|---|---|---|
| `subproc_main+0x620` | mimalloc subprocess counter | `ldadd` (ldadd8_relax) x2, `mi_arena_try_alloc_at` | `ldadd` x11, same function |
| `subproc_main+0x628` | mimalloc subprocess word | `casl` (cas8_rel) x2 + plain `ldr` x2, `mi_arena_try_alloc_at` | `casl` x11 + plain `ldr` x11, same |
| `subproc_main+0x630` | mimalloc subprocess counter | `ldadd` x2 | `ldadd` x11 |
| arena `0x28fd4000440` | mimalloc arena bitmap chunk | `casal` x2, plain `ldr`, `ldar`; `mi_bchunk_try_find_and_clear{,8}` | `casal` x11, `ldar` x11; `mi_bchunk_try_find_and_clear` |
| arena `0x28fd4000600` | arena bitmap | `ldsetal` x2, `mi_arena_try_alloc_at` | `ldsetal` x11 |
| arena `0x28fd4000640` | arena bitmap | `ldsetal`, `casal`, plain `ldr`; `mi_bchunk_setN` | `ldsetal` x11; `mi_bchunk_setN` |
| `0xfffff75bf548` (4 B) | glibc `struct pthread` word of the worker | `casa` (cas4_acq) in `__pthread_enable_asynccancel`; plain `ldr` in it and in `start_thread` | plain `ldr` in `pthread_detach` |

Cause: thread 2 (Lean `lthread` running libuv `uv_run`) allocates through the **shared mimalloc arena**
(subproc_main + arena bitmaps), as main does throughout the signing run. The glibc `pthread_detach` in main
reads a `struct pthread` word that the worker CASes.

## Consequence for the two options burn-3 named

- **Widen the sync set (gap e) is NOT sufficient.** Pairs on `subproc_main+0x628`, arena `0x440`/`0x640` and
  the pthread word are **plain LDR vs atomic RMW**. The LDRs are C11 relaxed atomic loads in mimalloc and glibc,
  compiled to plain `ldr`. At the ISA level they are data accesses under any sync-set choice. Even with all
  exclusives/LSE in the sync set, these pairs stay races. DRF-SC with relaxed loads mixed in is not what
  Watt et al. provide (inferred).
- **Change the signer:** remove the cross-thread allocator sharing. For example, thread 2 never allocates
  after the handshake, or uses a separate mimalloc arena/subprocess, or the signer runs single-threaded (no libuv
  thread). The pthread_detach/asynccancel word would also have to go: no detach, or a design in which main
  never reads the worker pd after the handshake.

These are design choices for Doug/boss. This lane only reports.

## Method

- `t5.c` (ptrace tracer): native run to the clone3 event, then **single-steps both threads** to the main
  exit_group. For every load/store/atomic/DC ZVA/SVE-memory instruction it logs
  (thread, segment, pc offset, insn, x[Rn]|sp, x[Rm], x[Rt]). Segments: worker 0 -> 1 at its STLR
  (`v1_worker+0x2c`), main 0 -> 1 at `__wrap_pthread_create+0x74` (after its LDAR saw the flag).
  Run: 59 s. Main 7,884,888 steps / 2,418,080 memops; worker 42,052 steps / 18,389 memops; 0 SVE memops
  (`t5.log`).
- `dec.py`: effective address/size/kind from objdump text + logged registers (all addressing modes present:
  imm, pre/post-index, register-offset with extend/shift, pairs, LDAR/STLR, LSE CAS/SWP/LD<op>; two byte-copy
  instructions that objdump prints as `.word` are decoded by hand).
- `z1an.py`: 8-byte granule join of the two footprints. A pair counts when it is cross-thread, concurrent
  (every pair except worker seg 0 x main seg 1), has at least one write, and is not both sync. Found 9 granules;
  `z1bytes.py` re-checks bytes exactly, leaving 7 locations (table).
- **Not decoded:** 60,977 main-thread memops in the vDSO (`clock_gettime`, pc in `[vdso]`). They are
  main-stack and vvar accesses. The only main-stack bytes the worker touches are the handshake block (fn/arg
  loads and the STLR), and those are ordered by the handshake. vvar is excluded from Race (A-F7d).
- **Scope:** one run, one interleaving (ptrace-scheduled). The worker blocks in epoll_pwait at step 42,052
  and never wakes (matches census). Kernel accesses are not traced. A different interleaving could change
  mimalloc choices; the arena sharing is structural (inferred).
- The raw trace (97 MB) is not committed; it stays in the lane scratch, hash in SHA256SUMS.
