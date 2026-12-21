/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SimdView

/-!
# D2879: FP/AdvSIMD enabled for EL0 and not lazily trapped

Deployment constraint stating that EL1/EL2/EL3 FP/AdvSIMD trap controls permit
EL0 FP/AdvSIMD execution without trapping (`CPACR_EL1.FPEN`, `CPTR_EL2` FPEN/TFP,
`CPTR_EL3.TFP`) and the core is not in Streaming SVE mode (`FEAT_SME = false` or
`PSTATE.SM = 0`).

Directly discharges `IsaWitness.Forms.TwoRun.Simd.Granted (Simd.view s.regs)`
with zero additional regime hypotheses, uniformly across VHE and non-VHE
configurations and whether EL2/EL3 are present or absent.
-/

@[expose] public noncomputable section
namespace OSWitness.Deploy.SimdEnabled
open ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std (State featureAt)
open IsaWitness.Forms.Impl
open IsaWitness.Forms.TwoRun
set_option autoImplicit false

/-- Register-level FP/AdvSIMD enablement without lazy trapping (D2879). -/
structure RegsEnabled (r : Regs) : Prop where
  /-- When not in a VHE host regime, `CPACR_EL1.FPEN = 0b11` (EL0/EL1 FP/AdvSIMD enabled). -/
  cpacrFpen : SimdAccess.hostAt r = false →
    _get_CPACR_EL1_Type_FPEN (Register.CPACR_EL1.get r) = 3#2
  /-- When EL2 is active, `CPTR_EL2.FPEN = 0b11` (VHE/E2H) or `CPTR_EL2.TFP = 0` (non-VHE). -/
  cptrEl2 : SimdAccess.el2At r = true →
    if SimdAccess.el2TrapUsesFpen r
    then _get_CPTR_EL2_Type_FPEN (Register.CPTR_EL2.get r) = 3#2
    else _get_CPTR_EL2_Type_TFP (Register.CPTR_EL2.get r) = 0#1
  /-- When EL3 is implemented, `CPTR_EL3.TFP = 0` (no EL3 FP/AdvSIMD trap). -/
  cptrEl3 : SimdAccess.hasEL3 r = true →
    _get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get r) = 0#1
  /-- Not in Streaming SVE mode (`FEAT_SME = false` or `PSTATE.SM = 0`). -/
  nonStream : featureAt r .FEAT_SME = false ∨ r.PSTATE.SM = 0#1

/-- State-level D2879 deployment predicate: FP/AdvSIMD enabled for EL0 at state `s`. -/
abbrev Holds (s : State) : Prop := RegsEnabled s.regs

private theorem bool_active_eq (el2 el3 ns sel2 allowed : Bool) :
    (if el2 then if el3 then if ns then true else if sel2 then allowed else false else true else false) =
      (el2 && (!el3 || ns || (sel2 && allowed))) := by
  cases el2 <;> cases el3 <;> cases ns <;> cases sel2 <;> cases allowed <;> rfl

theorem view_active_eq (r : Regs) :
    (Simd.view r).active = SimdAccess.el2At r := by
  exact bool_active_eq _ _ _ _ _

private theorem bool_isHost_eq (vhe act host : Bool) :
    (if vhe then if act then host else false else false) = (vhe && act && host) := by
  cases vhe <;> cases act <;> cases host <;> rfl

theorem view_isHost_eq (r : Regs) :
    (Simd.view r).isHost = SimdAccess.hostAt r := by
  change (if featureAt r .FEAT_VHE then if (Simd.view r).active then SimdAccess.hostBits r else false else false) =
    (featureAt r .FEAT_VHE && SimdAccess.el2At r && SimdAccess.hostBits r)
  rw [view_active_eq]
  exact bool_isHost_eq _ _ _

/-- D2879 register enablement discharges `IsaWitness.Forms.TwoRun.Simd.Granted` uniformly
across all EL2/EL3/VHE regimes. -/
theorem granted_of_regs {r : Regs} (h : RegsEnabled r) :
    Simd.Granted (Simd.view r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hHost
    rw [view_isHost_eq] at hHost
    have hfpen := h.cpacrFpen hHost
    simp only [Simd.view, SimdAccess.el1FpenDisabled, hfpen]
    decide
  · intro hAct
    rw [view_active_eq] at hAct
    have h2 := h.cptrEl2 hAct
    simp only [Simd.view]
    by_cases hf : SimdAccess.el2TrapUsesFpen r = true
    · simp only [hf, ↓reduceIte] at h2 ⊢
      simp only [SimdAccess.el2TrapFpenDisabled, h2]
      have hlsb : (Sail.BitVec.extractLsb (3#2) 0 0 == 0#1) = false := by decide
      have hne : (3#2 == 1#2) = false := by decide
      simp only [hlsb, hne, Bool.false_and, Bool.false_or]
    · have hff : SimdAccess.el2TrapUsesFpen r = false := Bool.eq_false_iff.mpr hf
      simp only [hff, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      simp only [SimdAccess.el2TrapTfp, h2]
      decide
  · simp only [Simd.view]
    by_cases h3 : SimdAccess.hasEL3 r = true
    · have ht := h.cptrEl3 h3
      simp only [h3, SimdAccess.el3TrapEnabled, ht]
      decide
    · have h3f : SimdAccess.hasEL3 r = false := Bool.eq_false_iff.mpr h3
      simp only [h3f, Bool.false_and]
  · intro hStr
    simp only [Simd.view, SimdAccess.streaming] at hStr
    rcases h.nonStream with hSme | hSm
    · simp [hSme] at hStr
    · simp [hSm] at hStr

/-- 1-line projection from `OSWitness.Deploy.SimdEnabled.Holds` to IW `Simd.Granted`. -/
theorem granted {s : State} (h : Holds s) :
    Simd.Granted (Simd.view s.regs) :=
  granted_of_regs h

/-- Convenience constructor when all three enable controls are set unconditionally. -/
theorem regsEnabled_of_unconditional {r : Regs}
    (h1 : _get_CPACR_EL1_Type_FPEN (Register.CPACR_EL1.get r) = 3#2)
    (h2f : _get_CPTR_EL2_Type_FPEN (Register.CPTR_EL2.get r) = 3#2)
    (h2t : _get_CPTR_EL2_Type_TFP (Register.CPTR_EL2.get r) = 0#1)
    (h3 : _get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get r) = 0#1)
    (hs : featureAt r .FEAT_SME = false ∨ r.PSTATE.SM = 0#1) :
    RegsEnabled r where
  cpacrFpen _ := h1
  cptrEl2 _ := by split <;> assumption
  cptrEl3 _ := h3
  nonStream := hs

/-- Convenience constructor for a VHE host regime (e.g. stock Linux on GB10 under `D-VHE`)
where `CPTR_EL2.FPEN = 0b11` governs EL0 AdvSIMD and `FEAT_SME = false`. -/
theorem regsEnabled_of_vhe_host {r : Regs}
    (hHost : SimdAccess.hostAt r = true)
    (hFpen : SimdAccess.el2TrapUsesFpen r = true)
    (h2 : _get_CPTR_EL2_Type_FPEN (Register.CPTR_EL2.get r) = 3#2)
    (h3 : _get_CPTR_EL3_Type_TFP (Register.CPTR_EL3.get r) = 0#1)
    (hSme : featureAt r .FEAT_SME = false) :
    RegsEnabled r where
  cpacrFpen hFalse := by simp [hHost] at hFalse
  cptrEl2 _ := by simp only [hFpen, ↓reduceIte]; exact h2
  cptrEl3 _ := h3
  nonStream := Or.inl hSme

end OSWitness.Deploy.SimdEnabled
end
