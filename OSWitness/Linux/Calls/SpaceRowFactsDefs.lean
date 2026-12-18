/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State

@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- `k'` is `k` with only the space fields replaced. -/
def SpaceRowEdit (k k' : LinuxK) : Prop :=
  ∃ R S L T B, k' = { k with regions := R, stored := S, lazyFree := L, stackReserve := T, brk := B }

end OSWitness.Linux
end
