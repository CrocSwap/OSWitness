/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.ChipSelectionFacts
public import OSWitness.Deploy.PlacementUse

public section
namespace OSWitness.Deploy
open OSWitness.Chip OSWitness.Contract
set_option autoImplicit false
variable {a b : ChipAssumptions} {cpus : List Nat}

/-- The selected on-core predicates determine the full view agreement,
including features. No agreement is required outside this CPU set. -/
theorem ChipMatchesOn.agree_iff (h : ChipMatchesOn a b cpus) :
    a.AgreeOn cpus ↔ b.AgreeOn cpus := by
  constructor
  · intro agree i hi j hj s t left right
    exact agree i hi j hj s t ((h.transfer hi).mpr left) ((h.transfer hj).mpr right)
  · intro agree i hi j hj s t left right
    exact agree i hi j hj s t ((h.transfer hi).mp left) ((h.transfer hj).mp right)

theorem DeploymentConstraints.reference_agrees {O : OSContract} (d : DeploymentConstraints O)
    {iso : Bool} (policy : PlacementMatches d.placement cpus iso)
    (chip : ChipMatchesOn d.chip b cpus) : b.AgreeOn cpus :=
  chip.agree_iff.mp (d.agree_of_placement policy)

/-- To use a deployment's agreement proof on a reference state, each
side still needs its own on-core evidence. -/
theorem DeploymentConstraints.view_eq {O : OSContract} (d : DeploymentConstraints O)
    {iso : Bool} (policy : PlacementMatches d.placement cpus iso)
    (chip : ChipMatchesOn d.chip b cpus)
    {i j : Nat} (hi : i ∈ cpus) (hj : j ∈ cpus) {s t : IsaWitness.Std.State}
    (left : d.chip.onCore i s) (right : b.onCore j t) : idViewOf s = idViewOf t :=
  d.reference_agrees policy chip i hi j hj s t ((chip.transfer hi).mp left) right

end OSWitness.Deploy
end
