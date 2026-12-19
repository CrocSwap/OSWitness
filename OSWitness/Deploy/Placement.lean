/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface

@[expose] public section
namespace OSWitness.Deploy
set_option autoImplicit false

/-- Bind both placement fields to a requested policy. CPU lists denote sets, so
order and repetitions are immaterial. No empty policy is admissible.
The isolation bit records a request. Enforcing affinity and isolation on a
running task needs separate operating-system evidence. -/
def PlacementMatches (policy : PlacementPolicy) (eligible : List Nat)
    (requireIsolation : Bool) : Prop :=
  policy.cpus ≠ [] ∧
  (∀ cpu, cpu ∈ policy.cpus ↔ cpu ∈ eligible) ∧
  policy.isolated = requireIsolation

end OSWitness.Deploy
end
