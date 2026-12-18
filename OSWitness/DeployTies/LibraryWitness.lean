/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface
import CertiFFI.Card.OS.Standard.V1Witness

/-! Non-vacuity of deployment meanings. The negative states are counterexamples to
the predicates, without any claim that the deployment admits those states. -/
public section
namespace OSWitness.DeployTies
open OSWitness.Contract OSWitness.Deploy ArmFull
open IsaWitness.Std (State)
set_option autoImplicit false

theorem debugSat : ∃ s : State, ExtDebugQuiet s :=
  ⟨OSWitness.Standard.V1W11M.stM, OSWitness.Standard.V1Witness.st_extDebug⟩

set_option maxRecDepth 20000 in
theorem debugFal : ∃ s : State, ¬ ExtDebugQuiet s := by
  let s := { OSWitness.Standard.V1W11M.stM with regs := Register._EDSCR.set 0x4000 OSWitness.Standard.V1W11M.stM.regs }
  refine ⟨s, fun h => ?_⟩
  have hde := h (.sys32 ._EDSCR 14 1 0#1) (by exact List.Mem.head _)
  revert hde
  unfold s
  decide +kernel


private def leaf (pa : Nat) (af : Bool) : OSWitness.Machine.MapEntry :=
  ⟨pa, ⟨true, true, false⟩, ⟨0xff, 3, false⟩, af, false, none⟩

private noncomputable def mapped (pa : Nat) (af : Bool) : UserSide :=
  ⟨(userSide OSWitness.Standard.V1W11M.stM).regs,
   fun va => if va = 0x20000 then some (leaf pa af) else none,
   fun va => if va = 0x20000 then some 0 else none⟩

/-- AF is set on an existing mapping without changing its target. -/
theorem flagSat : ∃ u v : UserSide, HwFlagUpdate u v := by
  refine ⟨mapped 0x40000 false, mapped 0x40000 true, rfl, rfl, ?_⟩
  intro va _
  by_cases h : va = 0x20000
  · subst va
    exact .inr ⟨leaf 0x40000 false, leaf 0x40000 true, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact .inl ⟨by simp only [mapped, ite_eq_right h], by simp only [mapped, ite_eq_right h]⟩

/-- Same transition except that the PA also changes, which SameUpToHW forbids. -/
theorem flagFal : ∃ u v : UserSide, ¬ HwFlagUpdate u v := by
  refine ⟨mapped 0x40000 false, mapped 0x41000 true, fun h => ?_⟩
  have step := h.2.2 0x20000 (by simp [InBuffers])
  simp [mapped, SameUpToHW, leaf] at step

end OSWitness.DeployTies
end
