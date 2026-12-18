/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface
public import OSWitness.DeployTies.LibraryStates

/-! Non-vacuity of deployment meanings. The negative states are counterexamples to
the predicates, without any claim that the deployment admits those states. -/
public section
namespace OSWitness.DeployTies
open OSWitness.Contract OSWitness.Deploy ArmFull
open IsaWitness.Std (State)
set_option autoImplicit false

set_option maxRecDepth 20000 in
theorem debugQuiet (m : Std.ExtHashMap Nat (BitVec 8)) : ExtDebugQuiet (debugState m) := by
  have h : (IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms.take 9).all
      (·.holds (debugState ∅).regs) = true := by decide +kernel
  exact List.all_eq_true.mp h

theorem debugSat : ∃ s : State, ExtDebugQuiet s :=
  ⟨debugState ∅, debugQuiet ∅⟩

set_option maxRecDepth 20000 in
theorem debugFal : ∃ s : State, ¬ ExtDebugQuiet s := by
  let s := { (debugState ∅) with regs := Register._EDSCR.set 0x4000 (debugState ∅).regs }
  refine ⟨s, fun h => ?_⟩
  have hde := h (.sys32 ._EDSCR 14 1 0#1) (by exact List.Mem.head _)
  revert hde
  unfold s
  decide +kernel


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
