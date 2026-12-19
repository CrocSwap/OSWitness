/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.DeploymentProfile

@[expose] public section
namespace OSWitness.Deploy
open IsaWitness.Chip.GB10 (El0Profile)
set_option autoImplicit false

/-- One ordered sweep of the selected CPUs. Each row contains the three
EL0 readings. This records neither the feature table nor any intervening state. -/
def IdViewSample (cpus : List Nat) (expected : El0Profile)
    (rows : List (Nat × El0Profile)) : Prop :=
  cpus ≠ [] ∧ cpus.Nodup ∧ rows = cpus.map (fun cpu => (cpu, expected))

end OSWitness.Deploy
end
