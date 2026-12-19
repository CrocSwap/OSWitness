/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SealLink
public import OSWitness.Standard.V1CutLink

/-!
# Proof of the link from a seal cut (Doug D2651)

`structLink` proves `StructLink` from the structural inputs alone. `sealLink` follows by
`StructLink.link`. The four hardware clauses (C2, HwISA, the `covTTW` slot and `SealCovRange`)
are not used. They stay separate targets.

The proof relabels each receipt's history with its repark marks as sources (`relabel`: same
actions, records and births), so the existing cut lemmas (`Observed.path`, `Observed.run`,
`Observed.boundaries`, `Boundaries.toView`) apply to it unchanged.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.SealLink
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open OSWitness.Standard.V1ProcessFrame OSWitness.Standard.SealHardware
open IsaWitness.Std (State)
set_option autoImplicit false

open Classical in
/-- The history of `b` with each marked repark as its source. A mark overrides the recorded
source at its index. Marks are not a census of reparks: an unmarked index may carry
`Source.repark` from the receipt itself, so no exhaustive repark count follows from `S.repark`
alone (V db69). -/
def relabel (S : Obs) (b : Receipt) : History :=
  { b.history with source := fun i => if S.repark b i then .repark else b.history.source i }

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat} {filters : List (List Nat)} {S : Obs}
  {X : LinuxK → State → Prop}

/-- The local laws are `Ystep` of the relabelled history. -/
theorem LocalLaws.ystep (laws : LocalLaws vvar vdso fa real D tidOf S) {b : Receipt}
    (hb : S.actual b) : Ystep vvar vdso fa real D tidOf (relabel S b) := by
  intro i st k l hs hk hl
  rcases laws b hb i st k l hs hk hl with ⟨hm, hr⟩ | ⟨hm, hr⟩
  · simp only [relabel, hm, if_true]
    exact hr
  · simp only [relabel, hm, if_false]
    exact hr

/-- The cut execution of `b` is that of its relabelled history. -/
theorem CutExec.observed (exec : CutExec real tidOf main S) {b : Receipt} (hb : S.actual b) :
    Observed real (S.atomicOK b) b.start b.kernel main b.run (relabel S b) :=
  let o := (exec b hb).1
  ⟨o.init, o.start, o.sc, o.first, o.length, o.births⟩

/-- The cut facts of an actual receipt, from the seal configuration, the signed
correspondence and the cut execution. `StartsAt`'s spawn half comes from birth attribution
through `Observed.births`. -/
theorem StructInputs.cut (inp : StructInputs vvar vdso fa real D tidOf main filters S X)
    {b : Receipt} (hb : S.actual b) : Cut tidOf main filters b.run b.kernel b.history.seq := by
  obtain ⟨hthr, hfil, hmode⟩ := inp.sealCut b.kernel b.start (inp.atSeal b hb)
  obtain ⟨_, hstart, _, _, _, hord⟩ := inp.corresponds b hb
  obtain ⟨o, first, born, live, unique⟩ := inp.exec b hb
  refine ⟨hthr, hfil, hmode, ⟨b.start, hstart⟩, live, unique, ⟨first, ?_⟩, hord⟩
  intro j st hj hn
  obtain ⟨i, hi, hbi⟩ := born j st hj hn
  obtain ⟨a, ha, sp⟩ := (o.births i st.n).mp hbi
  exact ⟨i, a, hi, ha, sp⟩

/-- **The structural link (D2651).** -/
theorem structLink : StructLink vvar vdso fa real D tidOf main filters S X := by
  intro inp b hb
  have cut := inp.cut hb
  have obs := CutExec.observed inp.exec hb
  have laws := LocalLaws.ystep inp.laws hb
  have bd := obs.boundaries laws inp.policy cut
  obtain ⟨v, k, s, hv⟩ := bd.toView obs.length obs.first
  have last : b.history.ks.getLast? = some k := by
    have len : b.history.ks.length = b.history.seq.length + 1 := obs.length
    rw [List.getLast?_eq_getElem?, len, Nat.add_sub_cancel]
    exact hv.tail.1
  exact ⟨cut, cut.single (obs.path laws) inp.policy,
    obs.noBirth laws inp.policy cut.installed cut.mode,
    (inp.corresponds b hb).2.2.2.2.1, obs.run laws inp.policy cut, bd,
    v, k, s, hv, last, inp.ends b hb k s last hv.tail.2.1⟩

/-- **The link (D2651).** The hardware clauses are inputs of `SealLink` that this proof does
not use. They stay separate targets. -/
theorem sealLink {C : IsaWitness.Std.MemModel.ChipMemConfig}
    {covTTW : List Sail.ConcurrencyInterfaceV1.Event → Prop} :
    SealLink vvar vdso fa real D tidOf main filters S X C covTTW :=
  StructLink.link structLink

/-! ## Binding the walk-write slot (IW D2640, IW 4c0a6dad6) -/

/-- The AF/dirty walk-write slot at the IW predicate: every recorded user-cycle log satisfies
`Thread.CoveredTTW Thread.armCls` (IW D2640). -/
abbrev TTWCoveredArm (S : Obs) : Prop :=
  TTWCovered S (IsaWitness.Std.MemModel.Bridge.Thread.CoveredTTW
    IsaWitness.Std.MemModel.Bridge.Thread.armCls)

/-- **The link at the IW walk-write predicate.** `sealLink` with `covTTW` bound to
`Thread.CoveredTTW Thread.armCls`. The four hardware clauses stay separate targets. -/
theorem sealLinkArm {C : IsaWitness.Std.MemModel.ChipMemConfig} :
    SealLink vvar vdso fa real D tidOf main filters S X C
      (IsaWitness.Std.MemModel.Bridge.Thread.CoveredTTW
        IsaWitness.Std.MemModel.Bridge.Thread.armCls) :=
  sealLink

end OSWitness.Standard.SealLink
end
