# C4 obligation map (Doug D2167; Lane CO, concurrency-5e08)

What each OS-side hypothesis of IsaWitness's multi-threaded run theorems (Lane CO, C1-C3) maps to in
OSWitness. Source list: IsaWitness `docs/memmodel/C4-DESIGN-DRAFT.md` §1 plus burn-5's review M2
(20261217T061409).

Standing caveat: OSWitness v1 trusts only the single-threaded premise `Deploy.SeqAArch64`, plus
`ExecSingleThread`. The multi-threaded run relation `Drafts.SCRunK` and its premise
`Drafts.DrfScAArch64` are a v2 draft and are NOT trusted (Z1: the 872a signer is racy). Every
multi-threaded C1-C3 consumer therefore stays conditional on that draft. This map says which OSWitness
clause discharges each hypothesis once a multi-threaded premise is trusted.

| C1-C3 hypothesis (IsaWitness) | Discharged by (OSWitness) | Status |
|---|---|---|
| `OSAtomicObligation ExecutesRun StepOK` (`Std/MemModel/Interface/Run`) | the `atomicOK` of the run relation: `Deploy.KernelStep ∨ Deploy.WakeStep ∨ Deploy.EnvAtomicStep` (`SeqRunK`; `Drafts.SCRunK` for the multi-threaded form) | by definition of the run relation; a bridge lemma is P6 |
| `ThreadRegContinuity R thr caller` (`Release/Export/MemModelRunMT`) | `Machine.SCRun`, last clause: consecutive steps of one thread chain registers (`b.pre.regs = a.post.regs`) | clause on main |
| syscall effect on registers | `CallEffect.FramedSsbs` (`CallsFramed` law), `CallOutcome` | law on main |
| N1, environment writes (vvar, AF/DBM, rseq by the env agent) | `EnvAtomicStep`: `OneWord` (one aligned 8-byte word per step), or a content-preserving re-home, or a lazy zero | clause on main |
| N1, silent events (fault/interrupt path) | `LawsC4.SilentConfined`: only own rseq kernel fields, or a lazy-free zero. Multi-word rseq writes are atomic in the model, and any peer access adjacent to them is a `Drafts.Race` (a kernel step is not env-exempt) | NEW (D2167), proved for `linuxOS` (`linuxOS_silentConfined`); witness `linuxOS_silent_changes` |
| N1, silent rseq fixup precision (Doug D2276, burn-5 C2) | `Contract.RseqUpdate` inside a named critical section allows the abort redirect OR the registers kept (the 7.0 fixup can fail before `instruction_pointer_set`, then `SIGSEGV` is forced). Linux is precise (`Linux.SilentK`: kept registers only with `SilentSegv`); the contract cannot say that without signal state in `SilentRseq` | OPEN; no consumer relies on the redirect today (v1 `critical = none`); witness `linuxOS_silent_rseq_segv_in_cs` |
| N1, call writes to sync words (futex `WAKE_OP`/PI, `clear_child_tid`, robust list) | `SyncOfWords` gives aligned 4-byte sync buffers, but NOT one atomic step per word: a row may write `uaddr` and `uaddr2` in one step, and the robust-list exit writes are undeclared (ledger F8 REJECT) | OPEN; harmless under `ExecSingleThread`; needed before any v2 multi-threaded premise |
| `WriterProtocol v ex ws rd` (seqlock writer) | `Linux/Vdso`: `vvarWordStep` / `wordRule` (one aligned word per env step; seq goes odd before data) via `EnvAtomicStep` + `provided.timeOK` | clause on main; mapping lemma is P3 |
| `ExtToWrites` (reader does not write vvar) | `KernelRegionsVvar` (kernel regions are not user-writable) + `ResumeShape`/`MapWithin` (the present mappings lie inside the region set) | laws on main; mapping lemma is P3 |
| VdsoCode placement (`VdsoAnchor`: decoded LDR/DMB ISHLD/LDP/DMB ISHLD/LDR) | `LawsC4.VdsoMapped` (shape) as a DEPLOYMENT obligation: Linux allows munmap/mremap of `[vdso]`. Decoding of the image words is IsaWitness-side (P5) | NEW shape (D2167); discharge P3/P5 |
| `ConformsRunMTBarSail` | chip side (IsaWitness C2 ledger), not OS | n/a |
| O-StxrFail | model side (Sail), not OS | n/a |

Not stated, by decision (burn-5 H1(ii); boss flag 20261217T061446): a futex wait/wake ordering law
(`SwitchFrom` skips waiting threads). No C1-C3 consumer needs the `WAKE -> woken` edge, and the guard
would restrict the model's behaviours, adding trust. The rejected patch is kept in GB10
`~/fleet/rw/osw-conc/.scratch/p4-guard.patch`.
