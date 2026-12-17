/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1W11M.Profile
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.ModelIface.Step.Export.L6DebugRegisters
import IsaWitness.Release.Export.SveV1.Step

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

open IsaWitness.Std.Cycle.Proof IsaWitness.ModelIface.Step.S3DcVa

theorem software : KernelMaintainedCfg stM.regs := by
  have atoms : ∀ a ∈ kernelMaintainedCfgAtoms, a.holds stM.regs = true := by decide +kernel
  refine ⟨atoms, .inr ?_, mair, ?_⟩
  · decide +kernel
  · unfold EL0E0pd1 EL0E0pd1Of; decide +kernel

theorem off : Debug.Off stM := by
  haveI := SveV1.stepSupplier
  have user : Debug.UserCtx stM :=
    ⟨rfl, rfl, chip.noAArch32Above, chip.securityEncoding, chip.aa64el0, census.pmuCounters⟩
  refine ⟨?_, ⟨⟨2#32, ?_, rfl, rfl, .inr rfl⟩, ?_, ?_⟩,
    speOff_of_regs user chip.nonSecure software, rfl,
    brbeOff_of_regs user chip.nonSecure software⟩
  · decide +kernel
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDSCR.get t.regs) 30 29
      (BitVec.slice (Register.MDCCSR_EL0.get t.regs) 29 2)) t = _
    rw [h.1]
    congr 1
  · intro t h
    refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
    change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
    rw [h.1]
    congr 1
  · decide +kernel


theorem memOk : Mem.Store.MemPremises stM := by
  exact ⟨rfl, rfl, rfl⟩

theorem cfgScope : CfgScope stM := by unfold CfgScope; decide +kernel

theorem maintained : OsMaintainedPremises stM := by
  refine ⟨software, off, ?_, ⟨?_, ?_⟩, ⟨chip.intCfg.1, chip.intCfg.2.2.1, ?_⟩,
    memOk, ?_, rfl, dataBacked⟩
  all_goals first | rfl | decide +kernel

end OSWitness.Standard.V1W11M
