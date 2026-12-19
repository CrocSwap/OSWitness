/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.ResumeMaintains
public import OSWitness.Deploy.ChipSelectionFacts
public import OSWitness.Deploy.PlacementUse

public section
namespace OSWitness.Deploy
open OSWitness.Chip OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

theorem resumeMaintains_iff (O : OSContract) (obs : ObserverPolicy)
    (chip : ChipAssumptions) (p : PlacementPolicy) :
    ResumeMaintains O.resumeInv obs chip p.cpus ↔
    ∀ s k tid, O.resumeInv s k tid → obs.Quiet s →
      (∃ c ∈ p.cpus, chip.onCore c s) → IsaWitness.Std.Cycle.ModelEmulatorOff s →
      IsaWitness.Std.Release.OsMaintainedPremises s := by
  constructor
  · rintro h s k tid inv quiet ⟨c, mem, here⟩
    exact h s k tid inv quiet c mem here
  · exact fun h s k tid inv quiet c mem here => h s k tid inv quiet ⟨c, mem, here⟩

theorem DeploymentConstraints.maintains_reference {O : OSContract}
    (d : DeploymentConstraints O) {ref : ChipAssumptions} {cpus : List Nat} {iso : Bool}
    (placement : PlacementMatches d.placement cpus iso)
    (chip : ChipMatchesOn d.chip ref cpus) :
    ResumeMaintains O.resumeInv d.observers ref cpus := by
  intro s k tid inv quiet c mem here off
  exact d.maintains_on placement mem inv quiet ((chip.transfer mem).mpr here) off

end OSWitness.Deploy
end
