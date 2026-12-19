/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.IdViewSampleFacts
public import OSWitness.Deploy.Placement

public section
namespace OSWitness.Deploy
open OSWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Relate a sampled row to a state on a selected CPU. The full view,
including features, requires a separate on-core witness and chip agreement. -/
theorem IdViewSample.on_selected {cpus : List Nat} {rows : List (Nat × El0Profile)}
    {policy : PlacementPolicy} {iso : Bool} {chip : ChipAssumptions} {view : IdView}
    (sample : IdViewSample cpus ⟨view.ctr, view.dczid, view.cntfrq⟩ rows)
    (placement : PlacementMatches policy cpus iso) (agree : chip.AgreeOn policy.cpus)
    {ref cpu : Nat} {base s : State}
    (selected : ref ∈ cpus) (anchor : chip.onCore ref base) (known : idViewOf base = view)
    (mem : cpu ∈ policy.cpus) (here : chip.onCore cpu s) :
    (cpu, (⟨(idViewOf s).ctr, (idViewOf s).dczid, (idViewOf s).cntfrq⟩ : El0Profile)) ∈ rows ∧
    (idViewOf s).features = view.features := by
  have eq := (agree cpu mem ref ((placement.2.1 ref).mpr selected) s base here anchor).trans known
  rw [eq]
  exact ⟨(sample.reading cpu _).mpr ⟨(placement.2.1 cpu).mp mem, rfl⟩, rfl⟩

end OSWitness.Deploy
end
