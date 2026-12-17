/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.V1
public import OSWitness.Linux.OS
public import IsaWitness.Chip.Interface.GB10
public import IsaWitness.Chip.Interface.Discharge
/-!
# The v1 cycle-start premises, derived (Doug D1702, D1707)

`OsMaintainedPremises` at a v1 resume, from the Linux resume invariant (`LinuxCfg`), the v1
observer policy (`Quiet`), the chip (the resuming core matches the GB10 profile) and the model's
emulator-termination switch. `dataBacked` is the invariant's `LinuxMemBacked` conjunct (D1709).
`v1Maintains` is the `maintains` field of the v1 deployment at `linuxOS`, no longer a parameter.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1Cfg
open OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux
open IsaWitness.Std (State Atom featureAt)
open IsaWitness.Chip (MatchesChipFull)
open IsaWitness.Chip.GB10 (gb10 core)
set_option autoImplicit false

/-- GB10's EL0 ID view (Doug D2052): `CTR_EL0 = 0x9444c004`, `DCZID_EL0 = 0x4` and
`CNTFRQ_EL0 = 1000000000`, read by `mrs` at EL0 on all 20 cores (gb10, taskset -c 0..19,
2026-12-16; CTR as in docs/ledger-research/measure/m7.out), and one feature table `F₀` shared by
every core. `F₀` is a parameter: only the features GB10Data decides are claimed (through
`MatchesChipFull`); the rest are unknown but the same on every core. -/
def gb10IdView (F₀ : ArmFull.Feature → Bool) : OSWitness.Chip.IdView :=
  ⟨0x9444c004#64, 0x4#64, 1000000000#64, F₀⟩

/-- The GB10 chip: a state is on core `c` when its registers match some core of the GB10 profile
(IDs, decided features, IMPDEF vector lengths). Its Cortex-X925 and Cortex-A725 tables differ only
on FEAT_RPRFM (X925 decides it false; A725 leaves it undecided), and the v1 signer has no RPRFM
instruction: `objdump -d` (GNU binutils 2.42) of signer-1657-p2 (sha256 07fea54d...) has 0 `rprfm`
and 0 `prfm` lines, and no undecoded word (sve-byte, 2026-12-16).

A core state also shows GB10's EL0 ID view (`gb10IdView F₀`, Doug D2052), so every core of the CPU
set agrees on it (A-F5, `gb10Chip_agree`). Matching the profile alone does not pin `CTR_EL0`,
`DCZID_EL0`, `CNTFRQ_EL0` or the features GB10Data leaves undecided (`V1Vacuity.not_agree`). -/
def gb10Chip (F₀ : ArmFull.Feature → Bool) : OSWitness.Chip.ChipAssumptions :=
  ⟨fun _ s => MatchesChipFull gb10 s.regs ∧ OSWitness.Chip.idViewOf s = gb10IdView F₀⟩

/-- A-F5 at GB10: every core of any CPU set agrees on the EL0 view. -/
theorem gb10Chip_agree (F₀ : ArmFull.Feature → Bool) (cpus : List Nat) :
    (gb10Chip F₀).AgreeOn cpus :=
  fun _ _ _ _ _ _ h h' => h.2.trans h'.2.symm

/-- A feature every GB10 core decides the same way. -/
theorem gb10Feat {r : ArmFull.Regs} (m : MatchesChipFull gb10 r) (f : ArmFull.Feature) (v : Bool)
    (h : ∀ i, (core i).implemented f = some v) : featureAt r f = v := by
  obtain ⟨i, p, _⟩ := m
  exact p.2.2 f v (h i)

theorem gb10_params {r : ArmFull.Regs} (m : MatchesChipFull gb10 r) :
    IsaWitness.Std.ImplementationParametersWellFormed r := by
  have sme := gb10Feat m .FEAT_SME false (fun i => by unfold core; split <;> rfl)
  have fa := gb10Feat m .FEAT_SME_FA64 false (fun i => by unfold core; split <;> rfl)
  obtain ⟨i, _, impl⟩ := m
  have len := impl.1 128 (by
    change (core i).microarchitecture.maxSveVectorBits = _
    unfold core; split <;> rfl)
  simp only [IsaWitness.Std.ImplementationParametersWellFormed,
    IsaWitness.Std.maximumNonStreamingVectorLength, fa, sme, len, Bool.false_eq_true, ite_false,
    false_implies, and_true]
  exact List.mem_cons_self

theorem gb10_syncCfg {r : ArmFull.Regs} (m : MatchesChipFull gb10 r) :
    IsaWitness.Std.UserView.CycleSynchronousEntryConfig r :=
  ⟨⟨gb10Feat m .FEAT_AA64EL0 true (fun i => by unfold core; split <;> rfl),
    gb10Feat m .FEAT_AA32EL0 false (fun i => by unfold core; split <;> rfl),
    ⟨gb10Feat m .FEAT_AA32EL1 false (fun i => by unfold core; split <;> rfl),
     gb10Feat m .FEAT_AA32EL2 false (fun i => by unfold core; split <;> rfl),
     gb10Feat m .FEAT_AA32EL3 false (fun i => by unfold core; split <;> rfl)⟩,
    gb10Feat m .FEAT_SME false (fun i => by unfold core; split <;> rfl),
    gb10Feat m .FEAT_RME false (fun i => by unfold core; split <;> rfl),
    gb10Feat m .FEAT_PFAR false (fun i => by unfold core; split <;> rfl),
    gb10Feat m .FEAT_BRBE false (fun i => by unfold core; split <;> rfl),
    gb10Feat m .FEAT_GCS false (fun i => by unfold core; split <;> rfl),
    gb10_params m⟩,
   gb10Feat m .FEAT_TME false (fun i => by unfold core; split <;> rfl),
   gb10Feat m .FEAT_NV2 false (fun i => by unfold core; split <;> rfl)⟩

theorem linuxCfg_software {s : State} (h : LinuxCfg s) (q : v1Observers.Quiet s) :
    IsaWitness.Std.Cycle.KernelMaintainedCfg s.regs := by
  refine ⟨?_, h.edscrNonDebug, h.mair, h.e0pd1⟩
  have off : IsaWitness.Std.Debug.Off s := q.2.1 rfl rfl
  have spe := q.2.2.2.1 rfl
  have brbe := q.2.2.2.2.1 rfl
  have ext := q.2.2.2.2.2 rfl
  intro a ha
  simp only [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ext _ (by simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms])
  · exact ext _ (by simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms])
  · have := off.mdscr.1
    simp only [Atom.holds, beq_iff_eq]
    exact this
  · have := off.mdscr.2
    simp only [Atom.holds, beq_iff_eq]
    exact this
  · exact spe _ (by simp)
  · exact spe _ (by simp)
  · exact spe _ (by simp)
  · exact spe _ (by simp)
  · exact brbe _ (by simp)
  · exact brbe _ (by simp)

/-- The v1 cycle-start premises at a resume, from the Linux resume invariant, the v1 observer
policy, the chip and the model's emulator switch (Doug D1702, D1707, D1709). -/
theorem v1Maintains {F₀ : ArmFull.Feature → Bool} {vvar vdso : OSWitness.Machine.VA} {fa}
    {s : State} {k : LinuxK} {tid : Nat}
    (hR : (linuxOS vvar vdso fa).resumeInv s k tid) (hQ : v1Observers.Quiet s)
    (hC : ∃ c ∈ v1Placement.cpus, (gb10Chip F₀).onCore c s)
    (hE : IsaWitness.Std.Cycle.ModelEmulatorOff s) :
    IsaWitness.Std.Release.OsMaintainedPremises s := by
  obtain ⟨_, _, m, _⟩ := hC
  have cfg : LinuxCfg s := hR.2.2.2.1
  have soft := linuxCfg_software cfg hQ
  have atom : ∀ a ∈ IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms, a.holds s.regs = true :=
    soft.atoms
  have osec := atom (.sys64 .OSECCR_EL1 0 32 0#32)
    (by simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms])
  have edesr := atom (.sys32 .EDESR 0 32 0#32)
    (by simp [IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms])
  simp only [Atom.holds, beq_iff_eq] at osec edesr
  exact
    { software := soft
      debugOff := hQ.2.1 rfl rfl
      catchQuiet := osec
      cycleReady := ⟨hE, by simpa [IsaWitness.Std.EdesrZero] using edesr⟩
      syncCfg := gb10_syncCfg m
      memCfg := ⟨gb10Feat m .FEAT_LSE2 true (fun i => by unfold core; split <;> rfl),
        gb10Feat m .FEAT_MTE2 false (fun i => by unfold core; split <;> rfl), cfg.noAlignCheck⟩
      pmuUserOff := hQ.2.2.1 rfl
      noStep := hQ.1 rfl
      dataBacked := hR.2.2.2.2 }

end OSWitness.Standard.V1Cfg
end
