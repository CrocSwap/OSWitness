/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1Cfg
public import OSWitness.Linux.LaunchWitness
public import OSWitness.Deploy.Premise
public import OSWitness.Standard.V1W11M.Backed
public import OSWitness.Standard.V1W11M.Debug
public import IsaWitness.ModelIface.Core.Export.ModelFacts
/-!
# The v1 resume premises are satisfiable (burn-3 N1/N1', osw/linuxcfg)

The whole Linux resume invariant (`linuxResumeInv`: `ResumeBase`, `MapWithin`, the PAC keys,
`LinuxCfg` and `LinuxMemBacked`), the v1 observer policy (`Quiet`), the GB10 chip match and the
model's emulator switch hold together at one concrete state and kernel record. The state is
`V1W11M.st`: IsaWitness's GB10 witness `W11.st` (CPU 0, Cortex-A725 r0p1, the measured VHE host
configuration, `vheWitness`, with four table pages and one code page) with the measured `CTR_EL0`
and `CNTFRQ_EL0`, so it shows GB10's ID view (`gb10IdView`, D2052). `DataMemoryBacked` there is
`V1W11M.dataBacked` and `Debug.Off` is `V1W11M.off` (W11's proofs, re-checked at the new state);
the rest is decided on the concrete registers. The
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
open OSWitness.Standard.V1W11M renaming stM → st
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
   fun _ _ => OSWitness.Standard.V1W11M.off,
   fun _ => by unfold IsaWitness.Std.PerfUserAccessOff; decide +kernel,
   fun _ => by decide +kernel,
   fun _ => by decide +kernel,
   fun _ => st_extDebug⟩

/-- The full-permission anonymous region (the witness kernel record maps every address). -/
def fullRegion : Region := ⟨⟨true, true, true⟩, .anon⟩

/-- The witness shows GB10's measured EL0 ID view, with its own feature table as `F₀`. -/
theorem st_idView : OSWitness.Chip.idViewOf st = gb10IdView (IsaWitness.Std.featureAt st.regs) := by
  have c : st.regs.bank_BitVec_64 .CTR_EL0 = 0x9444c004#64 := by decide +kernel
  have d : st.regs.bank_BitVec_64 .DCZID_EL0 = 0x4#64 := by decide +kernel
  have f : st.regs.bank_BitVec_64 .CNTFRQ_EL0 = 1000000000#64 := by decide +kernel
  unfold OSWitness.Chip.idViewOf gb10IdView
  rw [c, d, f]

/-- **N1'.** The whole v1 resume invariant, the observer policy, the chip match (with the measured
ID view, D2052) and the emulator switch are jointly satisfiable. -/
theorem v1_resume_nonvacuous :
    ∃ (F₀ : ArmFull.Feature → Bool) (s : State) (k : LinuxK), linuxResumeInv s k 0 ∧
      v1Observers.Quiet s ∧ (∃ c ∈ v1Placement.cpus, (gb10Chip F₀).onCore c s) ∧
      IsaWitness.Std.Cycle.ModelEmulatorOff s := by
  obtain ⟨_, k₀, _, _⟩ := OSWitness.Linux.B5Witness.linuxLaunch_init_admits
  refine ⟨_, st, { k₀ with regions := fun _ => some fullRegion, pacKeys := fun _ => pacKeysOf st },
    ⟨?_, ?_, rfl, st_linuxCfg, OSWitness.Standard.V1W11M.dataBacked⟩, st_quiet,
    ⟨0, by decide, st_matched, st_idView⟩, ?_⟩
  · unfold OSWitness.Contract.ResumeBase; decide +kernel
  · intro va e _
    exact ⟨fullRegion, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · unfold IsaWitness.Std.Cycle.ModelEmulatorOff; decide +kernel

/-- **D2055 (B) non-vacuity.** For every declared footprint, a Linux launch whose kernel record is
grounded at `v1Deploy`'s declaration (`LaunchGroundAt`: the main thread owns exactly `fp s`, no
other thread owns anything, and there is no synchronization location, as v1 declares none). The
launch is `linuxLaunch_init_admits`'s with the ghost records set; `linuxLaunch.init` does not read
them. -/
theorem v1_launchGround_nonvacuous (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (path : List UInt8)
    (fp : State → List Buffer) (chip agree mt) (E : RealRun → Prop) :
    ∃ s k tid, (linuxOS vvar vdso fa).launch.init s k tid ∧
      LaunchGroundAt (linuxOS vvar vdso fa)
        (v1Deploy (linuxOS vvar vdso fa) path fp chip agree mt E) s k tid := by
  classical
  obtain ⟨s, k, tid, h⟩ := OSWitness.Linux.B5Witness.linuxLaunch_init_admits
  refine ⟨s, { k with owner := fun va => if InBuffers (fp s) va then some tid else none,
                      syncSet := fun _ => False }, tid, h, ?_, ?_, ?_⟩
  · intro va
    show ((if InBuffers (fp s) va then some tid else none) = some tid ∧ ¬ False) ↔
      InBuffers (fp s) va
    by_cases hv : InBuffers (fp s) va <;> simp [hv]
  · intro tid' va hne hown
    change (if InBuffers (fp s) va then some tid else none) = some tid' ∧ ¬ False at hown
    split at hown
    · exact hne (Option.some.inj hown.1).symm
    · exact absurd hown.1 (by simp)
  · intro va
    show False ↔ InBuffers [] va
    exact ⟨False.elim, fun ⟨_, hb, _⟩ => absurd hb List.not_mem_nil⟩

end OSWitness.Standard.V1Witness
end
