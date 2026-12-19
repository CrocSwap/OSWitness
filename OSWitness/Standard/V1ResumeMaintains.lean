/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.ResumeMaintainsFacts
public import OSWitness.Standard.V1Cfg
public import OSWitness.Standard.V1IdViewFacts

public section
namespace OSWitness.Standard.V1Cfg
open OSWitness.Machine OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux
open OSWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false

theorem v1ResumeMaintains (vvar vdso : VA) (fa) (F₀ : ArmFull.Feature → Bool) :
    ResumeMaintains (linuxOS vvar vdso fa).resumeInv v1Observers (gb10Chip F₀)
      v1Placement.cpus :=
  (resumeMaintains_iff (linuxOS vvar vdso fa) v1Observers (gb10Chip F₀) v1Placement).mpr
    (fun _ _ _ => v1Maintains)

/-- The sample accounts for a row. The resume invariant, observer policy,
chip and emulator switch independently supply the software premises. -/
theorem v1Resume_sample (vvar vdso : VA) (fa) {F₀ : ArmFull.Feature → Bool}
    {rows : List (Nat × El0Profile)} (sample : IdViewSample cpuIds OSWitness.Generated.el0 rows)
    {s : IsaWitness.Std.State} {k : LinuxK} {tid c : Nat}
    (inv : (linuxOS vvar vdso fa).resumeInv s k tid) (quiet : v1Observers.Quiet s) (mem : c ∈ v1Placement.cpus)
    (here : (gb10Chip F₀).onCore c s) (off : IsaWitness.Std.Cycle.ModelEmulatorOff s) :
    IsaWitness.Std.Release.OsMaintainedPremises s ∧
    (c, (⟨(idViewOf s).ctr, (idViewOf s).dczid, (idViewOf s).cntfrq⟩ : El0Profile)) ∈ rows ∧
    (idViewOf s).features = F₀ :=
  ⟨v1ResumeMaintains vvar vdso fa F₀ s k tid inv quiet c mem here off,
    gb10IdView_sample sample mem here⟩

end OSWitness.Standard.V1Cfg
end
