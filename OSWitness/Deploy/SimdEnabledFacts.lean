/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.SimdEnabled

/-!
# D2879 facts: necessity of each FP/AdvSIMD enable control

Shows that violating any of the four clauses of `OSWitness.Deploy.SimdEnabled.RegsEnabled`
actually falsifies `IsaWitness.Forms.TwoRun.Simd.Granted (Simd.view r)`.
-/

public section
namespace OSWitness.Deploy.SimdEnabled
open ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std (State featureAt)
open IsaWitness.Forms.Impl
open IsaWitness.Forms.TwoRun
set_option autoImplicit false

/-- When not in VHE host mode, `CPACR_EL1.FPEN = 0b00` (trapped) violates `Simd.Granted`. -/
theorem not_granted_of_cpacr_zero {r : Regs}
    (hHost : SimdAccess.hostAt r = false)
    (hFpen : _get_CPACR_EL1_Type_FPEN (Register.CPACR_EL1.get r) = 0#2) :
    ¬ Simd.Granted (Simd.view r) := by
  intro hg
  have h1 := hg.1 (by rw [view_isHost_eq]; exact hHost)
  simp only [Simd.view, SimdAccess.el1FpenDisabled, hFpen] at h1
  exact absurd h1 (by decide)

/-- When EL2 is active with VHE/E2H, `CPTR_EL2.FPEN = 0b00` violates `Simd.Granted`. -/
theorem not_granted_of_cptr_el2_fpen_zero {r : Regs}
    (hEl2 : SimdAccess.el2At r = true)
    (hUses : SimdAccess.el2TrapUsesFpen r = true)
    (hFpen : _get_CPTR_EL2_Type_FPEN (Register.CPTR_EL2.get r) = 0#2) :
    ¬ Simd.Granted (Simd.view r) := by
  intro hg
  have h2 := hg.2.1 (by rw [view_active_eq]; exact hEl2)
  simp only [Simd.view, hUses, ↓reduceIte, SimdAccess.el2TrapFpenDisabled, hFpen] at h2
  have hlsb : (Sail.BitVec.extractLsb (0#2) 0 0 == 0#1) = true := by decide
  simp only [hlsb, Bool.true_or] at h2
  exact absurd h2 (by decide)

/-- When EL2 is active without E2H, `CPTR_EL2.TFP = 1` violates `Simd.Granted`. -/
theorem not_granted_of_cptr_el2_tfp_one {r : Regs}
    (hEl2 : SimdAccess.el2At r = true)
    (hUses : SimdAccess.el2TrapUsesFpen r = false)
    (hTfp : _get_CPTR_EL2_Type_TFP (Register.CPTR_EL2.get r) = 1#1) :
    ¬ Simd.Granted (Simd.view r) := by
  intro hg
  have h2 := hg.2.1 (by rw [view_active_eq]; exact hEl2)
  simp only [Simd.view, hUses, Bool.false_eq_true, ↓reduceIte, SimdAccess.el2TrapTfp, hTfp] at h2
  exact absurd h2 (by decide)

/-- When EL3 is implemented, `CPTR_EL3.TFP = 1` violates `Simd.Granted`. -/
theorem not_granted_of_cptr_el3_tfp_one {r : Regs}
    (hEl3 : SimdAccess.hasEL3 r = true)
    (hTfp : _get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get r) = 1#1) :
    ¬ Simd.Granted (Simd.view r) := by
  intro hg
  have h3 := hg.2.2.1
  simp only [Simd.view, hEl3, SimdAccess.el3TrapEnabled, hTfp] at h3
  exact absurd h3 (by decide)

end OSWitness.Deploy.SimdEnabled
end
