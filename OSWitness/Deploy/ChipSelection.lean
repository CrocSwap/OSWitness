/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Chip.Interface

@[expose] public section
namespace OSWitness.Deploy
open OSWitness.Chip
set_option autoImplicit false

/-- Exact agreement of two on-core predicates over selected CPUs.
Require an inhabitant on each selected CPU to rule out empty relations.
An inhabitant is a model state, with no assertion about physical scheduling. -/
def ChipMatchesOn (chosen reference : ChipAssumptions) (cpus : List Nat) : Prop :=
  cpus ≠ [] ∧ ∀ c ∈ cpus, (∃ s, chosen.onCore c s) ∧
    ∀ s, chosen.onCore c s ↔ reference.onCore c s

end OSWitness.Deploy
end
