/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State

@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- Arguments `a, b, c, d` (the rest 0). -/
def args4 (a b c d : BitVec 64) : Fin 6 → BitVec 64 := fun j =>
  if j = 0 then a else if j = 1 then b else if j = 2 then c else if j = 3 then d else 0#64

namespace B5Witness

end B5Witness
end OSWitness.Linux
end
