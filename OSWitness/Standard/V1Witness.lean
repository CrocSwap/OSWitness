/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1Cfg
public import IsaWitness.Release.Export.L6SplitReady
public import IsaWitness.ModelIface.Core.Export.ModelFacts
/-!
# The v1 resume premises are satisfiable (burn-3 N1, osw/linuxcfg)

`linuxResumeInv`'s configuration part (`LinuxCfg`), the v1 observer policy (`Quiet`), the GB10
chip match and the model's emulator switch hold together at one concrete state: IsaWitness's
GB10 witness state `Mapped.start` (CPU 0, Cortex-A725 r0p1, the VHE host configuration measured on
GB10, `vheWitness`, with a four-level page table). So these premises are not jointly
contradictory, and `Trust` is not vacuously true for runs that resume. `Debug.Off` there is
IsaWitness's `L6SplitReady.debug_off`; the rest is decided on the concrete registers.
`LinuxMemBacked` (`DataMemoryBacked`) is argued separately in the ledger row.
-/
@[expose] public section
namespace OSWitness.Standard.V1Witness
open OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux OSWitness.Standard.V1Cfg
open IsaWitness.Std (State)
open IsaWitness.Chip (MatchesChipFull)
open IsaWitness.Chip.GB10 (gb10)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start witnessPe witnessCore witnessFeatures)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem start_extDebug :
    ∀ a ∈ IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms.take 9, a.holds start.regs = true := by
  have h : (IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms.take 9).all
      (·.holds start.regs) = true := by decide +kernel
  exact List.all_eq_true.mp h

theorem start_linuxCfg : LinuxCfg start where
  extDebug := start_extDebug
  edscrNonDebug := by decide +kernel
  mair := by
    unfold IsaWitness.Std.MairEncodingsWellFormed IsaWitness.Std.MairByteOk; decide +kernel
  e0pd1 := by
    unfold IsaWitness.Std.Cycle.EL0E0pd1 IsaWitness.Std.Cycle.EL0E0pd1Of; decide +kernel
  noAlignCheck := by decide +kernel

theorem start_matched : MatchesChipFull gb10 start.regs := by
  refine ⟨witnessPe, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b h
    change some _ = some b at h
    cases h
    unfold IsaWitness.Chip.RegisterBits.holds
    decide +kernel
  · intro b h
    change some _ = some b at h
    cases h
    unfold IsaWitness.Chip.RegisterBits.holds
    decide +kernel
  · intro f v h
    have bound : Sail.Int.toNatChecked (num_of_Feature f) < 259 := by
      cases f <;> decide
    have inv : Feature_of_num (Sail.Int.toNatChecked (num_of_Feature f)) = f := by
      cases f <;> rfl
    change witnessFeatures[Sail.Int.toNatChecked (num_of_Feature f)]! = v
    change witnessCore.implemented f = some v at h
    rw [getElem!_pos witnessFeatures _ bound, witnessFeatures, Vector.getElem_ofFn]
    simp only [inv, h, Option.getD_some]
  · intro n h
    change some 128 = some n at h
    cases h
    decide +kernel
  · intro n h
    change none = some n at h
    cases h

theorem start_quiet : v1Observers.Quiet start :=
  ⟨fun _ => by decide +kernel,
   fun _ _ => IsaWitness.Release.L6.L5A.Split.debug_off,
   fun _ => by unfold IsaWitness.Std.PerfUserAccessOff; decide +kernel,
   fun _ => by decide +kernel,
   fun _ => by decide +kernel⟩

/-- **N1.** The v1 resume configuration, the observer policy, the chip match and the emulator
switch are jointly satisfiable (at `Mapped.start`, a GB10 CPU 0 state). -/
theorem v1_resume_cfg_nonvacuous :
    ∃ s : State, LinuxCfg s ∧ v1Observers.Quiet s ∧
      (∃ c ∈ v1Placement.cpus, gb10Chip.onCore c s) ∧
      IsaWitness.Std.Cycle.ModelEmulatorOff s ∧ OSWitness.Contract.ResumeBase s :=
  ⟨start, start_linuxCfg, start_quiet, ⟨0, by decide, start_matched⟩,
    by unfold IsaWitness.Std.Cycle.ModelEmulatorOff; decide +kernel,
    by unfold OSWitness.Contract.ResumeBase; decide +kernel⟩

end OSWitness.Standard.V1Witness
end
