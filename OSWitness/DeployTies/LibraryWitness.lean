/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface
public import OSWitness.Deploy.SimdEnabled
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


/-- Positive witness for D2879 (`OSWitness.Deploy.SimdEnabled.Holds`): all enable controls set,
`PSTATE.SM = 0`. -/
theorem simdSat : ∃ s : State, OSWitness.Deploy.SimdEnabled.Holds s := by
  let s0 := debugState ∅
  let r1 := Register.CPACR_EL1.set (3#64 <<< 20) s0.regs
  let r2 := Register.CPTR_EL2.set (3#64 <<< 20) r1
  let r3 := Register.CPTR_EL3.set 0#64 r2
  let r4 := { r3 with PSTATE := { r3.PSTATE with SM := 0#1 } }
  refine ⟨{ s0 with regs := r4 }, OSWitness.Deploy.SimdEnabled.regsEnabled_of_unconditional ?_ ?_ ?_ ?_ (Or.inr rfl)⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Negative witness for D2879: non-VHE state (`HCR_EL2 = 0`) with `CPACR_EL1 = 0` (`FPEN = 0b00`)
violates `OSWitness.Deploy.SimdEnabled.Holds`. -/
theorem simdFal : ∃ s : State, ¬ OSWitness.Deploy.SimdEnabled.Holds s := by
  let s0 := debugState ∅
  let r1 := Register.HCR_EL2.set 0#64 s0.regs
  let r2 := Register.CPACR_EL1.set 0#64 r1
  refine ⟨{ s0 with regs := r2 }, fun h => ?_⟩
  have hHost : IsaWitness.Forms.Impl.SimdAccess.hostAt r2 = false := by
    simp only [IsaWitness.Forms.Impl.SimdAccess.hostAt, IsaWitness.Forms.Impl.SimdAccess.hostBits]
    have hb : (ArmFull.Functions._get_HCR_EL2_Type_E2H (Register.HCR_EL2.get r2) +++
        ArmFull.Functions._get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r2) == 0b11#2) = false := by
      decide +kernel
    simp only [hb, Bool.and_false]
  have hf := h.cpacrFpen hHost
  revert hf
  decide +kernel

end OSWitness.DeployTies
end
