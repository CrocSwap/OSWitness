/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1Cfg
public import OSWitness.Linux.LaunchWitness
public import IsaWitness.Release.L6.L3A.W11.Backed
public import IsaWitness.Release.L6.L3A.W11.Debug
public import IsaWitness.ModelIface.Core.Export.ModelFacts
/-!
# The v1 resume premises are satisfiable (burn-3 N1/N1', osw/linuxcfg)

The whole Linux resume invariant (`linuxResumeInv`: `ResumeBase`, `MapWithin`, the PAC keys,
`LinuxCfg` and `LinuxMemBacked`), the v1 observer policy (`Quiet`), the GB10 chip match and the
model's emulator switch hold together at one concrete state and kernel record. The state is
IsaWitness's GB10 witness `W11.st` (CPU 0, Cortex-A725 r0p1, the measured VHE host configuration,
`vheWitness`, with four table pages and one code page). `DataMemoryBacked` there is IsaWitness's
`W11.dataBacked` and `Debug.Off` is `W11.off`; the rest is decided on the concrete registers. The
kernel record is a Linux launch record whose regions cover every address with full permissions and
whose thread keys are the state's. So these premises are not jointly contradictory, and `Trust` is
not vacuously true for runs that resume.
-/
@[expose] public section
namespace OSWitness.Standard.V1Witness
open OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux OSWitness.Standard.V1Cfg
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
open IsaWitness.Chip (MatchesChipFull)
open IsaWitness.Chip.GB10 (gb10)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe witnessCore witnessFeatures)
open IsaWitness.Release.L6.L3A.W11 (st)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem st_extDebug : ExtDebugQuiet st := by
  have h : (IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms.take 9).all
      (·.holds st.regs) = true := by decide +kernel
  exact List.all_eq_true.mp h

theorem st_linuxCfg : LinuxCfg st where
  edscrNonDebug := by decide +kernel
  mair := by
    unfold IsaWitness.Std.MairEncodingsWellFormed IsaWitness.Std.MairByteOk; decide +kernel
  e0pd1 := by
    unfold IsaWitness.Std.Cycle.EL0E0pd1 IsaWitness.Std.Cycle.EL0E0pd1Of; decide +kernel
  noAlignCheck := by decide +kernel

theorem st_matched : MatchesChipFull gb10 st.regs := by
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

theorem st_quiet : v1Observers.Quiet st :=
  ⟨fun _ => by decide +kernel,
   fun _ _ => IsaWitness.Release.L6.L3A.W11.off,
   fun _ => by unfold IsaWitness.Std.PerfUserAccessOff; decide +kernel,
   fun _ => by decide +kernel,
   fun _ => by decide +kernel,
   fun _ => st_extDebug⟩

/-- The full-permission anonymous region (the witness kernel record maps every address). -/
def fullRegion : Region := ⟨⟨true, true, true⟩, .anon⟩

/-- **N1'.** The whole v1 resume invariant, the observer policy, the chip match and the
emulator switch are jointly satisfiable. -/
theorem v1_resume_nonvacuous :
    ∃ (s : State) (k : LinuxK), linuxResumeInv s k 0 ∧ v1Observers.Quiet s ∧
      (∃ c ∈ v1Placement.cpus, gb10Chip.onCore c s) ∧
      IsaWitness.Std.Cycle.ModelEmulatorOff s := by
  obtain ⟨_, k₀, _, _⟩ := OSWitness.Linux.B5Witness.linuxLaunch_init_admits
  refine ⟨st, { k₀ with regions := fun _ => some fullRegion, pacKeys := fun _ => pacKeysOf st },
    ⟨?_, ?_, rfl, st_linuxCfg, IsaWitness.Release.L6.L3A.W11.dataBacked⟩, st_quiet,
    ⟨0, by decide, st_matched⟩, ?_⟩
  · unfold OSWitness.Contract.ResumeBase; decide +kernel
  · intro va e _
    exact ⟨fullRegion, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · unfold IsaWitness.Std.Cycle.ModelEmulatorOff; decide +kernel

end OSWitness.Standard.V1Witness
end
