/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface

@[expose] public section
namespace OSWitness.Deploy
open OSWitness.Chip
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Per-CPU form of the maintains field for a candidate resume invariant.
The emulator switch, observer policy and on-core evidence remain separate. -/
def ResumeMaintains {K Tid : Type} (inv : State → K → Tid → Prop)
    (obs : ObserverPolicy) (chip : ChipAssumptions) (cpus : List Nat) : Prop :=
  ∀ s k tid, inv s k tid → obs.Quiet s → ∀ c ∈ cpus, chip.onCore c s →
    IsaWitness.Std.Cycle.ModelEmulatorOff s → IsaWitness.Std.Release.OsMaintainedPremises s

end OSWitness.Deploy
end
