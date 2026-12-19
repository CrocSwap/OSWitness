/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.IdViewUse
public import OSWitness.Deploy.V1PlacementFacts
public import OSWitness.Standard.V1Cfg

public section
namespace OSWitness.Standard.V1Cfg
open OSWitness.Chip OSWitness.Deploy OSWitness.Deploy.V1
open IsaWitness.Chip.GB10
set_option autoImplicit false

/-- At a v1 resume the on-core premise supplies the full view. A sweep
alone cannot supply that premise, even if launch and exit samples agree. -/
theorem gb10IdView_sample {rows : List (Nat × El0Profile)}
    (sample : IdViewSample cpuIds OSWitness.Generated.el0 rows)
    {F₀ : ArmFull.Feature → Bool} {cpu : Nat} {s : IsaWitness.Std.State}
    (mem : cpu ∈ v1Placement.cpus) (here : (gb10Chip F₀).onCore cpu s) :
    (cpu, (⟨(idViewOf s).ctr, (idViewOf s).dczid, (idViewOf s).cntfrq⟩ : El0Profile)) ∈ rows ∧
    (idViewOf s).features = F₀ :=
  IdViewSample.on_selected (view := gb10IdView F₀) sample v1Placement_matches
    (gb10Chip_agree F₀ v1Placement.cpus) mem here here.2 mem here

end OSWitness.Standard.V1Cfg
end
