/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1W11M.Backed

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace OSWitness.Standard.V1W11M
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open IsaWitness.Std.Regime

theorem mair : MairEncodingsWellFormed stM.regs := by
  have h : ∀ i : Fin 8, MairByteOk stM.regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get
      stM.regs) i.val) ∧
      MairByteOk stM.regs (IsaWitness.Std.mairByte (Register.MAIR_EL2.get stM.regs) i.val) ∧
      MairByteOk stM.regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get stM.regs) i.val) := by
    unfold MairByteOk
    decide +kernel
  exact fun i hi => h ⟨i, hi⟩

theorem census : CensusReady stM.regs := by
  have h : DebugResourcesWellFormed stM.regs ∧ PmuCountersWellFormed stM.regs ∧
      PAMaxWellFormed stM.regs ∧ ZeroBlockWellFormed stM.regs ∧ BrbeRecordsWellFormed stM.regs ∧
      RmeDependencies stM.regs ∧ Res0WalkWellFormed stM.regs ∧ GptConfigWellFormed stM.regs ∧
      RealmEL2 stM.regs := by
    unfold DebugResourcesWellFormed DebugCountOk ZeroBlockWellFormed BrbeRecordsWellFormed
      RmeDependencies Res0WalkWellFormed GptConfigWellFormed RealmEL2
    decide +kernel
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,mair,i,j⟩

theorem chip : ChipPremises stM := by
  have h : ImplementationParametersWellFormed stM.regs ∧ SecurityEncodingValid stM.regs ∧
    CycleInterruptEntryConfig stM.regs ∧ NonSecureCycle stM.regs ∧
    ( featureAt stM.regs .FEAT_GCS = false →
    _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get stM.regs) = 0#1) ∧
    ( featureAt stM.regs .FEAT_LS64_V = true ∨ featureAt stM.regs .FEAT_LS64_ACCDATA = true →
    featureAt stM.regs .FEAT_LS64 = true) ∧
    ( featureAt stM.regs .FEAT_MTE_STORE_ONLY = false) ∧
    ( featureAt stM.regs .FEAT_MTE4 = true → featureAt stM.regs .FEAT_PAuth2 = true) ∧
    (
    (featureAt stM.regs .FEAT_SME = false →
      _get_CPTR_EL3_Type_ESM (Register.CPTR_EL3.get stM.regs) = 0#1) ∧
    (featureAt stM.regs .FEAT_S1PIE = false → featureAt stM.regs .FEAT_S1POE = false →
      _get_SCR_EL3_Type_PIEn (Register.SCR_EL3.get stM.regs) = 0#1)) := by
    unfold CycleInterruptEntryConfig Exception.EntryLivenessConfig noAArch32Above
      ImplementationParametersWellFormed ValidImplementedVectorLength SecurityEncodingValid
      NonSecureCycle
    decide +kernel
  obtain ⟨imp, sec, interrupt, ns, g, l, m, p, tr⟩ := h
  exact ⟨interrupt.1.1, interrupt.1.2.2.1, imp, sec, census, interrupt, ns, g, l, m, p, tr⟩

end OSWitness.Standard.V1W11M
