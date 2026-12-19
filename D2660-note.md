# D2660: the seal path as a transition system (statements only), r2

File: `OSWitness/Standard/V1SealStep.lean` (branch conc/d2660, off main, not for landing).
Every theorem is a `Prop` `def`. Nothing is proved and nothing is assumed.

## Shape
- `SealStep k st o k'`: a user cycle (`UserCycle`: Sail step, `Label` with the hardware cycle
  and its memory events, EL0 to EL0, record kept) or an `AtomicAction` (KernelStep with F1
  footprint / WakeStep / EnvAtomicStep / ReparkStep, no spawn).
- `Path k s seq ks os kf sf` (`PathOf SealStep`); `CardForm X Entry Concl`: for all `X k0 s0`,
  every path, the conclusion at every entry state. There is no `RealRun` in it.
- `RealSys.step` (the observed real steps) and `Adequate`, five separate local fields: `shape`
  (kind, EL0, replay `Label`, record kept), `isa` (`PointwiseHwISAC`), `sail` (the Sail step:
  MORE than HwISAC, stated as its own assumption), `mem` (`ReadsLatest`: observed READ bytes
  equal the Sail value from the current memory, trace single-threaded; writes, fetches and walks
  unconstrained), `kernel` (each kernel/wake/env/repark step meets its contract). Coverage is not
  local: it is `ExecutesPaths`. `RealIsModel`: adequacy turns real paths into model paths.
- `PlannedMemEquiv`: C2 conformance on the real cycles, plus walk-write coverage and range,
  gives `ReadsLatest` (O-B3b, then IW `exec_val_ttw`). One direction only.
- `ToReceipts` (4a, r2): under `Adequate` and `ExecutesPaths` there is a receipt source with the
  fixed atomic law `stepOK`. Every real path from an X state is an actual receipt with exactly
  its seq/ks/labels. Every actual receipt is a live path receipt whose sources are the actual ones
  (`sourceOf` = the receipt's own `Local` law: actual entry `t`, actual wake registers). The source
  satisfies `StructInputs`, so today's `structLink`/`sealLink` apply unchanged.
- (4b) dropped: `SCRun`/`CutExec` fix only register/memory continuity, so a receipt is not a
  full-state `Path` (V 9868 (1)). No equivalence is claimed.

## (5) Ledger rows (r2 ab30f707): proposed, NOT retired until ToReceipts is proved and V-passed
Would be retired, derived from `Adequate` + `ExecutesPaths` by `ToReceipts`:
- SealHardware.Corresponds: `runOf` and `Label` give it.
- SealLink.CutExec: SC from the path's state chaining, one thread, no birth.
- SealLink.Prefixes: prefixes of paths are paths.
- SealLink.EndLaws: the live part (`runOf` output = `O.Output kf`).
- SealLink.LocalLaws: receipt-scoped; repark marks are read from the steps, not supplied.
Replaced:
- SealHardware.SealHwISAC becomes `Adequate.isa`, plus `Adequate.sail`, which is strictly more and needs its own row.
- SealHardware.SealC2At becomes `Adequate.mem` (`ReadsLatest`). C2At survives only as
  the evidence route through `PlannedMemEquiv`.
- `Covers` (scope) becomes `ExecutesPaths`.
Survive unchanged:
- Deploy.Trust and Deploy.EndingCovers: launch domain, separate from the seal path.
- The terminal part of EndLaws (kill or exit endings). Paths here are live, so a
  terminal step needs its own constructor (not stated).
New premises: `Adequate` (5 local fields: shape with Label, isa, sail, mem, kernel) and `ExecutesPaths` (1, whole-run).

## (6) Executes
`DeploymentConstraints.Executes` is a field with 21 uses: Trust, TrustV0, EndingCovers,
ExecSingleThread, SeqViewSound (StatementsDefs), Covers, the MemLink family and v1Deploy.
It cannot become derived without changing `DeploymentConstraints` and every launch-domain
consumer. Proposal: keep the field. `ExecutesPaths` identifies it with the runs of real
paths from X states for the seal path, so it plays exactly the role of `Covers`. If
`v1Deploy` takes `E := fun x => ∃ path, ...` (V1.lean:36, `Executes = E` by rfl), it becomes
derived for that instance with no structure change.

## Open in the statements
- Terminal steps (kill/exit) are not in `SealStep`; terminal receipts are not covered.
- `CardForm` is prefix-endpoint safety only.
- `M.step` may be empty: non-vacuity needs `ExecutesPaths` plus an actual execution.
- Peers and spawns are excluded by `AtomicAction` (no spawn) and `st.n = main`; truthful local observation is assumed, not derived.

## Scope (V f363)
- `ExecutesPaths` is an iff on erased runs: it does not ensure coverage of physical steps or labels or distinct histories, and the nil path gives `D.Executes` even with `M.step` empty. Truthful coverage stays external.
- `Local` gives compatible entry/wake witnesses, not observed identity (`M.step` carries no such data).
- `ToReceipts` gives `StructInputs` only, not `LinkInputs` (C2, TTW, range). No full equivalence and no retirement.
