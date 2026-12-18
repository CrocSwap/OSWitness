/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.V1
public import OSWitness.Linux.OS
public import IsaWitness.Chip.Export.DeploymentFacts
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
open IsaWitness.Chip.GB10 (gb10 gb10_syncCfg gb10_lse2 gb10_mte2)
set_option autoImplicit false

/-- The kernel-visible register triple is checked on every CPU during generation.
The feature parameter still covers decisions the chip profile leaves open. -/
def gb10IdView (F₀ : ArmFull.Feature → Bool) : OSWitness.Chip.IdView :=
  ⟨OSWitness.Generated.ctr, OSWitness.Generated.dczid, OSWitness.Generated.cntfrq, F₀⟩

/-- A matching chip profile alone does not imply agreement on the user-visible registers.
Require the same view on every core in the placement. -/
def gb10Chip (F₀ : ArmFull.Feature → Bool) : OSWitness.Chip.ChipAssumptions :=
  ⟨fun _ s => MatchesChipFull gb10 s.regs ∧ OSWitness.Chip.idViewOf s = gb10IdView F₀⟩

/-- A-F5 at GB10: every core of any CPU set agrees on the EL0 view. -/
theorem gb10Chip_agree (F₀ : ArmFull.Feature → Bool) (cpus : List Nat) :
    (gb10Chip F₀).AgreeOn cpus :=
  fun _ _ _ _ _ _ h h' => h.2.trans h'.2.symm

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
      memCfg := ⟨gb10_lse2 m, gb10_mte2 m, cfg.noAlignCheck⟩
      pmuUserOff := hQ.2.2.1 rfl
      noStep := hQ.1 rfl
      dataBacked := hR.2.2.2.2 }

end OSWitness.Standard.V1Cfg
end
