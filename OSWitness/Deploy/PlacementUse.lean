/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Placement

public section
namespace OSWitness.Deploy
open OSWitness.Contract
set_option autoImplicit false
variable {O : OSContract} {eligible : List Nat} {iso : Bool}

/-- Transport the deployment's own agreement proof to the requested CPU set. -/
theorem DeploymentConstraints.agree_of_placement (d : DeploymentConstraints O)
    (h : PlacementMatches d.placement eligible iso) : d.chip.AgreeOn eligible := by
  intro a ha b hb
  exact d.agree a ((h.2.1 a).mpr ha) b ((h.2.1 b).mpr hb)

/-- A selected CPU still needs evidence that it is the resuming core. -/
theorem DeploymentConstraints.maintains_on (d : DeploymentConstraints O)
    (h : PlacementMatches d.placement eligible iso) {cpu : Nat} (selected : cpu ∈ eligible)
    {s : IsaWitness.Std.State} {k : O.K} {tid : O.Tid}
    (inv : O.resumeInv s k tid) (quiet : d.observers.Quiet s)
    (here : d.chip.onCore cpu s) (off : IsaWitness.Std.Cycle.ModelEmulatorOff s) :
    IsaWitness.Std.Release.OsMaintainedPremises s :=
  d.maintains s k tid inv quiet ⟨cpu, (h.2.1 cpu).mpr selected, here⟩ off

end OSWitness.Deploy
end
