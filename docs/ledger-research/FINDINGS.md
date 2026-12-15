# Findings and questions (D1558 ledger lane; not resolved here)

## Clause-level negatives found by measurement (GB10 7.0.0-1019-nvidia)

Each finding is a real kernel outcome that the current Lean clause rejects. Under A-F11 these are evidence
against the clause *as stated*. They are for burn-3 and boss; I do not change any `.lean`.

| # | Clause | Real outcome | Why the clause rejects it | Evidence |
|---|---|---|---|---|
| F1 | `writeRow` (frame) | `write(pipe, p, 100)` where `p` is an untouched private anonymous page, or an unfaulted page of a private file mapping: afterwards the page is **present** (`/proc/self/pagemap` bit 63: 0 → 1; `mincore` 0 → 1). | `CallEffect.Framed` requires `MapConfined e.mapEdits u.map u'.map`. With `mapEdits = []`, every VA must keep `none → none`, so the fault-in that `copy_from_user` does inside the call is forbidden. The row's own ledger mechanism cites this fault-in. | `measure/m2.out` |
| F2 | `writeRow` (success) | `write(open("/dev/null"), (void*)8, 1)` returns **1**; the buffer is never read. | Success requires `space.content i.k i.user (buf+j) = some b` for every j < n. Address 8 is unmapped, so `content` is `none` and no `bytes` exist. | `measure/m1.out` |
| F3 | `writeErrnos` / `writeRow` | `write()` on an unconnected UDP socket returns `-EDESTADDRREQ` (89). Upstream also allows ECONNRESET, ENOTCONN, EMSGSIZE, ENOBUFS, ETXTBSY (on some fs), ESPIPE is n/a (inferred). | `errno ∈ writeErrnos` and 89 is not in the list. `FileDesc` does not restrict object kinds, so sockets are in scope. | `measure/m1.out` |
| F4 | `mmapErrnos` / `mmapRow` | `mmap(a, 4096, PROT_READ, MAP_PRIVATE\|MAP_ANONYMOUS\|MAP_FIXED_NOREPLACE)` over an existing mapping returns `-EEXIST` (17). Also ENFILE, ETXTBSY and EINTR (killable mmap lock) are documented or possible (inferred). | `errno ∈ mmapErrnos` and 17 is not in the list. | `measure/m1.out` |
| F5 | C4 signal frame (DESIGN C4 "SVE records excluded in v1") | A SIGSEGV frame on GB10 carries the `__reserved` records `FPSIMD_MAGIC 0x46508001/528`, `ESR_MAGIC 0x45535201/16`, **`SVE_MAGIC 0x53564501/16`**, then the 0 terminator. The SVE record is a 16-byte header (vector length, no register payload) and is present even though the process never used SVE. | A frame spec that excludes the SVE record does not match the kernel's frame. Any user code that walks `__reserved` (E2 does) sees it. | `measure/m3.out` |
| F6 | C3 emulated MRS (DESIGN C3 lists MIDR and `ID_AA64*`) | `mrs mpidr_el1` from EL0 is also emulated: it reads **0x80000000** on every core. | C3 names only MIDR and the `ID_AA64*` registers. Source (cpufeature.c:4085-4150): MPIDR = SYS_MPIDR_SAFE_VAL, REVIDR = 0, all of CRm 2-7 sanitized (untracked = 0), CRm=1 not emulated. | `measure/m3.out` |

Confirmations (the clause matches the measurement): `pageSize` (4096), `protPerms` (write-only is readable;
exec-only and PROT_NONE reads raise SIGSEGV, consistent with FEAT_EPAN execute-only), the anonymous-zero part of
`mmapRow`, lazy fault-in (`mincore` 0 before touch), `auxvTypes` (the exact 24-entry order on 7.0.0-1019),
`linuxRseq` offsets (0/4/8/20/24 and `rseq_cs` 8/16/24 from the uapi header, compiled), all 31 `startupCalls`
numbers and `nrWrite`/`nrMmap` (`asm-generic/unistd.h`), all 15 errno values (`errno-base.h`, `errno.h`),
MIDR per core (0x410fd871 = A725 on CPUs 0-4 and 10-14; 0x410fd851 = X925 on CPUs 5-9 and 15-19),
`ID_AA64ISAR1_EL1` identical on all 20 CPUs (sanitized, 0x11101100211002), the forced-fault rule (a fault on a blocked
or on an ignored SIGSEGV kills by SIGSEGV), MADV_DONTNEED zero-fill, and MADV_FREE keeping data until reclaim.


| F10 | spine `Contract/Row.lean` `queryOnly` / `opaqueRead` (used by B2 Fstat, Read, Query, Fd, Sched) | `fstat`/`newfstatat` into a 128-byte buffer that straddles a PROT_NONE page return **-EFAULT with the 64 mapped bytes written**. `read` of a pipe into the same buffer gives -EFAULT with 64 bytes written; a regular file gives the short count 64 (`measure/m8-io.c`, `.out`). Source: fs/stat.c:502 `copy_to_user`; fs/pipe.c:343-346. arm64 `copy_to_user` writes byte by byte up to the fault. | The error branch of both templates requires `e.writes = []`. | measure/m8-io + source (flagged to boss 19:46Z: spine change or Linux-layer rows) |

## Findings on main c965d28 futex rows (source-checked, src 7.0.0-1019.19~24.04.2)

| # | Clause | Source | Issue |
|---|---|---|---|
| F7 | `futexCmd` (`(args 1).toNat % 128`) | include/uapi/linux/futex.h:28 `FUTEX_CMD_MASK = ~(FUTEX_PRIVATE_FLAG \| FUTEX_CLOCK_REALTIME)`; kernel/futex/syscalls.c:116 `cmd = op & FUTEX_CMD_MASK` | The kernel keeps bits 9-31 of `op` in `cmd`, so any op with a bit at or above 9 matches no case and returns -ENOSYS. `% 128` drops them and decodes, e.g., `0x203` as REQUEUE, declaring a uaddr2 sync word for a call the kernel rejects. This over-approximates `linuxSyncOf` (one extra declared word), so it is probably harmless, but it is not the kernel decoding. Also, CLOCK_REALTIME with any cmd other than WAIT_BITSET, WAIT_REQUEUE_PI or LOCK_PI2 gives -ENOSYS (:118-122). |
| F8 | `linuxSyncOf` ("only futex's") | kernel/fork.c:1478-1488 `mm_release`: on thread exit with `clear_child_tid` set and `mm_users > 1`, `put_user(0, clear_child_tid)` then `do_futex(..., FUTEX_WAKE)`; kernel/futex/core.c:1154 `exit_robust_list` -> :1015 `handle_futex_death`, cmpxchg at :1098 on each robust futex word | The kernel makes synchronization writes to user words outside any futex call. At thread exit (an `exit` row, and each non-last thread during `exit_group`) it writes the CHILD_CLEARTID word (the signer's clone3 sets CHILD_CLEARTID) and the robust-list futex words (glibc registers set_robust_list). A-F7b item 5 requires footprints for these kernel accesses, and `linuxSyncOf`, which is keyed on the call number only, omits them. |

## Questions for boss (design questions: not resolved here)

- **Q1 (ledger format).** The directive asks for a justification column, but `gates.py` fixes the header to 5
  columns, and DESIGN §8 lists 5 fields. Options: (a) keep the justification in `docs/ledger-research/rows.tsv`
  (done now); (b) add trailing columns 6-7 (`justification`, `proposed`), which `gates.py` tolerates because it
  checks `hdr[:5]` only. Recommend (b) if Doug wants one file. I have not added columns.
- **Q2 (gates on main).** `python3 tools/gates.py` fails G-dep on main 415a3e6, before any ledger change:
  "inherited IsaWitnessModel is not a dependency of IsaWitness". I cannot fast-forward main while that holds.
  Who owns the fix?
- **Q3 (F1).** Should call rows admit fault-in of the buffers they read or write (a `UserMap` change from `none` to
  a mapping within the region record), or should the contract split the in-call fault into a separate event? This
  affects every row that touches user memory.
- **Q4 (F2).** Should `writeRow` success be relative to the object (e.g. `/dev/null` consumes without reading), or
  should the read buffer be required to be readable only when the object reads it?
- **Q5 (C8 `Termination.core`).** Does `core` mean "the default action is core" or "a dump was written"? The
  kernel's WCOREDUMP bit is set only when a dump is produced (inferred). The signer sets PR_SET_DUMPABLE=0, so it
  never dumps.
- **Q6 (C3 scope).** Add MPIDR (constant 0x80000000, measured) and REVIDR (inferred) to the emulated-register
  clause, or keep C3 to MIDR + ID_* and treat the others as SIGILL? The measurement shows MPIDR is emulated.
- **Q7 (C4 frame, F5).** Include the 16-byte SVE header record in the v1 frame layout (the kernel always writes it
  on GB10 when SVE is present), or exclude it while keeping the "SVE unused" assumption explicit?
- **Q8 (kernel source): RESOLVED by D1559.** Source-verified findings: F2 = drivers/char/mem.c:421 `write_null` returns
  count without reading; F3 = net/ipv4/udp.c:1340 -EDESTADDRREQ; F4 = mm/mmap.c:413 -EEXIST; F1 = fs/pipe.c:488
  `copy_page_from_iter` (uaccess fault via arch/arm64/mm/fault.c:556). The ledger previously cited `mm/mmap.c:mmap_region`;
  in 7.0 it is mm/vma.c:2826. `kernel/rseq.c rseq_update_cpu_node_id/rseq_ip_fixup` no longer exist (rseq rework):
  the logic is include/linux/rseq_entry.h `rseq_set_ids_get_csaddr`/`rseq_update_user_cs`. An abort also requires the
  32-bit signature at abort_ip-4 (else the task dies), and the kernel clears rseq_cs on every update, even outside the CS.

## F11 (medium): the spine kills on a failed signal frame, but Linux kills only when SIGSEGV itself was being delivered

Spine `Contract/Event.lean:68` (D1596 item 5): `frameFails u k tid sig` leads to `.terminal (killedBy frameFailSig)`.
Linux 7.0.0-1019-nvidia, arm64:
- `arch/arm64/kernel/signal.c:1605` `setup_rt_frame`; `:1611` `ret |= !valid_user_regs`; `:1614` `signal_setup_done(ret, ...)`;
- `kernel/signal.c:3081`: `if (failed) force_sigsegv(ksig->sig)`;
- `kernel/signal.c:1682-1687`: `force_sigsegv(sig)` calls `force_fatal_sig(SIGSEGV)` when `sig == SIGSEGV`, otherwise `force_sig(SIGSEGV)`.
  The second case is an ordinary forced signal. It resets the action to the default only if SIGSEGV is blocked or ignored (the forced rule from D1596 item 5), so an installed, unblocked SIGSEGV handler runs.

For the signer (`docs/signal-census.md` §2), targets 1 and 2 install `segv_handler` for SIGSEGV and SIGBUS, and handler 33 too, all `SA_ONSTACK`.
A failed SIGBUS or signal-33 frame therefore queues a forced SIGSEGV. That SIGSEGV is delivered to `segv_handler` on the same alternate stack.
In a single thread the second frame has the same address and size, and the same registers, so it fails again (now with sig = SIGSEGV, which is fatal). The end state is killedBy SIGSEGV, as the spine says, after one extra delivery attempt.
If another thread changes the mapping between the two attempts, the second frame can succeed, and the process continues in `segv_handler`. The spine has no such outcome.

Options:
- (a) Linux instance: restrict `frameFails` to faults that persist across the retry. That is unprovable in general with concurrency.
- (b) Spine: when `sig != frameFailSig`, let `frameFails` lead to `Deliver ... frameFailSig true o` (the forced path), as the sigreturn rule already does at `Event.lean:120`.
- (c) Accept for v1, noting the race (signer: a frame failure needs a broken alternate stack, which the signer never unmaps).

Ledger: `linuxSignals` stays pending, with proposed verdict accept-with-note under (c). (b) is the exact model.

## F1 closed

F1 (call rows forbade the fault-in of a buffer they read) is closed by D1568 (61eed9f): `CallEffect.Framed` uses `MapConfinedRes` and `MemConfinedRes` (`Contract/Effects.lean:78-85`). Outside `writes`/`mapEdits`, a VA may change from `none` to present or back. The measured fault-in in `measure/m2.out` is therefore admitted. `writeRow` proposes accept.

## F11 closed

Closed by D1620 (main 80cf36d, option (b)): the spine Deliver now handles a failed frame for sig != frameFailSig by dequeuing sig (`SignalSpec.dequeue`) and delivering a forced frameFailSig from the user side the failed setup left (`SignalSpec.frameFailWrites`). Only a failed frame for frameFailSig itself kills. Linux rows: dequeueWith (SA_RESETHAND reset included), frameFailWritesWith, frameFailsWith, linuxSignals; all propose accept.
