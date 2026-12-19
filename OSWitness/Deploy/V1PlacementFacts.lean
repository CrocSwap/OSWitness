/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Placement
public import OSWitness.Deploy.V1Defs

public section
namespace OSWitness.Deploy.V1
open OSWitness.Contract IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The base policy requests the whole profile and does not request isolation. -/
theorem v1Placement_matches : PlacementMatches v1Placement (List.range gb10.peCount) false :=
  ⟨by decide +kernel, fun _ => Iff.rfl, rfl⟩

theorem v1Deploy_placement (O : OSContract) (path fp chip agree mt runs) :
    PlacementMatches (v1Deploy O path fp chip agree mt runs).placement
      (List.range gb10.peCount) false := v1Placement_matches

theorem v1Placement_off_set :
    ¬ PlacementMatches v1Placement (gb10.peCount :: cpuIds) false := by
  intro h
  have bad := (h.2.1 gb10.peCount).mpr (List.Mem.head _)
  exact Nat.lt_irrefl _ (List.mem_range.mp bad)

theorem v1Placement_no_isolation : ¬ PlacementMatches v1Placement cpuIds true :=
  fun h => Bool.false_ne_true h.2.2

end OSWitness.Deploy.V1
end
