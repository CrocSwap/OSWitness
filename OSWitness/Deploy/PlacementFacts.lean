/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Placement

public section
namespace OSWitness.Deploy
set_option autoImplicit false

theorem placementSat :
    ∃ policy : PlacementPolicy, ∃ eligible : List Nat, ∃ isolation : Bool,
      PlacementMatches policy eligible isolation :=
  ⟨⟨[0, 1], true⟩, [1, 0], true, by
    simp only [PlacementMatches, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by decide, fun _ => or_comm, trivial⟩⟩

theorem placementFal :
    ∃ policy : PlacementPolicy, ∃ eligible : List Nat, ∃ isolation : Bool,
      ¬ PlacementMatches policy eligible isolation :=
  ⟨⟨[0, 1], true⟩, [0], true, fun h =>
    (by decide : 1 ∉ ([0] : List Nat)) ((h.2.1 1).mp (by decide))⟩

theorem PlacementMatches.exists_cpu {p : PlacementPolicy} {eligible : List Nat} {iso : Bool}
    (h : PlacementMatches p eligible iso) : ∃ cpu, cpu ∈ p.cpus ∧ cpu ∈ eligible := by
  obtain ⟨cpu, mem⟩ := List.exists_mem_of_ne_nil p.cpus h.1
  exact ⟨cpu, mem, (h.2.1 cpu).mp mem⟩

theorem placement_empty (iso : Bool) : ¬ PlacementMatches ⟨[], iso⟩ [] iso :=
  fun h => h.1 rfl

theorem placement_missing_cpu : ¬ PlacementMatches ⟨[0], false⟩ [0, 1] false :=
  fun h => (by decide : 1 ∉ ([0] : List Nat)) ((h.2.1 1).mpr (by decide))

theorem placement_wrong_isolation : ¬ PlacementMatches ⟨[0], false⟩ [0] true :=
  fun h => Bool.false_ne_true h.2.2

end OSWitness.Deploy
end
