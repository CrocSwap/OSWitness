module
public import OSWitness.Standard.V1Witness
public import OSWitness.Standard.V1SeqView
/-!
# Two v1 deployment obligations are refutable as stated (boss D-free-fields, reviewer-2)

As first stated (before D2052 and D2055), `v1Deploy`'s `agree` and `launchFootprints` were false,
so a statement taking them as hypotheses was vacuous.

* `not_agree`: a chip whose `onCore` is `MatchesChipFull gb10` alone, which pins MIDR/REVIDR bits,
  decided features and vector lengths, but not `CTR_EL0`. The GB10 witness `W11.st` with `CTR_EL0`
  changed still matches, and the two disagree on `idViewOf`.
* `launchFootprints_false`: `linuxLaunch.init` does not constrain `LinuxK.syncSet`, so the Linux
  launch witness with every address a sync location is still a launch, while v1 declares no sync
  locations (`syncLocs0 = []`).
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1Vacuity
open OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux OSWitness.Standard.V1Cfg
open OSWitness.Machine OSWitness.Contract OSWitness.Chip
open IsaWitness.Std (State)
open IsaWitness.Chip (MatchesChipFull)
open IsaWitness.Chip.GB10 (gb10)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (witnessPe witnessCore witnessFeatures)
open OSWitness.Standard.V1W11M renaming stM → st
open Sail ArmFull ArmFull.Functions
open Sail.ConcurrencyInterfaceV1 (RegMap)
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- `CTR_EL0` incremented. -/
def ctrBank : RegMap Bank_BitVec_64 (BitVec 64) :=
  RegMap.set st.regs.bank_BitVec_64 .CTR_EL0 (st.regs.bank_BitVec_64 .CTR_EL0 + 1#64)

/-- The GB10 witness with `CTR_EL0` incremented. -/
def stCtr : State := { st with regs := { st.regs with bank_BitVec_64 := ctrBank } }

theorem stCtr_matched : MatchesChipFull gb10 stCtr.regs := by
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

/-- **Matching the profile does not give `agree`**: two GB10-matching states on core 0 disagree on
`CTR_EL0`. This is why `V1Cfg.gb10Chip` also pins the ID view (D2052). -/
theorem not_agree :
    ¬ (⟨fun _ s => MatchesChipFull gb10 s.regs⟩ : ChipAssumptions).AgreeOn v1Placement.cpus := by
  intro h
  have e := congrArg IdView.ctr
    (h 0 (by decide) 0 (by decide) st stCtr OSWitness.Standard.V1Witness.st_matched stCtr_matched)
  change st.regs.bank_BitVec_64 .CTR_EL0 = ctrBank .CTR_EL0 at e
  rw [ctrBank, RegMap.set_same] at e
  exact absurd e (by decide +kernel)

/-- **`launchFootprints` is false** at `linuxOS`, for every footprint: a Linux launch whose kernel
record makes every address a sync location, while v1 declares none. This is why the
`DeploymentConstraints.launchFootprints` field is gone: the grounding is now part of the trusted
run shape (`Premise.LaunchGround` in `SeqAArch64`, Doug D2055 (B)), witnessed by
`V1Witness.v1_launchGround_nonvacuous`. -/
theorem launchFootprints_false (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (path : List UInt8) (fp : State → List Buffer)
    (lf : ∀ s k tid, (linuxOS vvar vdso fa).launch.init s k tid →
      (∀ va, (linuxOS vvar vdso fa).threads.footprint k tid va ↔
        InBuffers ((v1LaunchCfg path fp).footprint0 s) va) ∧
      (∀ tid' va, tid' ≠ tid → ¬ (linuxOS vvar vdso fa).threads.footprint k tid' va) ∧
      (∀ va, (linuxOS vvar vdso fa).threads.syncLocs k va ↔
        InBuffers ((v1LaunchCfg path fp).syncLocs0 s) va)) : False := by
  obtain ⟨s, k, tid, h⟩ := OSWitness.Linux.B5Witness.linuxLaunch_init_admits
  have := ((lf s { k with syncSet := fun _ => True } tid h).2.2 0).mp trivial
  obtain ⟨_, hb, _⟩ := this
  exact absurd hb (List.not_mem_nil)

end OSWitness.Standard.V1Vacuity
