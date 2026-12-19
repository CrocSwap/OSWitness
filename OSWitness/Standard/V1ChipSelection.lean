/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.ChipSelectionFacts
public import OSWitness.Deploy.V1PlacementFacts
public import OSWitness.Standard.V1CfgDefs

public section
namespace OSWitness.Standard.V1Cfg
open OSWitness.Chip OSWitness.Deploy OSWitness.Deploy.V1
open IsaWitness.Chip.GB10
set_option autoImplicit false
variable {F G : ArmFull.Feature → Bool}

/-- The v1 relation ignores the CPU index. A single model state therefore
suffices for inhabitation. This makes no physical placement assertion. -/
theorem gb10Chip_matches_iff {s : IsaWitness.Std.State} (here : (gb10Chip F).onCore 0 s) :
    ChipMatchesOn (gb10Chip F) (gb10Chip G) v1Placement.cpus ↔ F = G := by
  constructor
  · intro h
    have other := (h.transfer (by decide +kernel : 0 ∈ v1Placement.cpus)).mp here
    exact congrArg IdView.features (here.2.symm.trans other.2)
  · rintro rfl
    exact .self v1Placement_matches.1 (fun _ _ => ⟨s, here⟩)

/-- The generated EL0 triple cannot distinguish two feature choices. -/
theorem gb10Chip_different_feature {s : IsaWitness.Std.State}
    (here : (gb10Chip F).onCore 0 s) {f : ArmFull.Feature} (diff : F f ≠ G f) :
    (gb10IdView F).ctr = (gb10IdView G).ctr ∧
    (gb10IdView F).dczid = (gb10IdView G).dczid ∧
    (gb10IdView F).cntfrq = (gb10IdView G).cntfrq ∧
    ¬ ChipMatchesOn (gb10Chip F) (gb10Chip G) v1Placement.cpus :=
  ⟨rfl, rfl, rfl, fun h => diff (congrFun ((gb10Chip_matches_iff here).mp h) f)⟩

end OSWitness.Standard.V1Cfg
end
