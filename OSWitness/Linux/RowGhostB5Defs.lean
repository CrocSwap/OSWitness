/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State

@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- A row keeps the ghost thread state: footprint owners and the sync set. -/
def RowKeepsGhost (row : CallRow LinuxK Nat) : Prop :=
  ∀ i e u', row i (.done e u') → e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet

end OSWitness.Linux
end
