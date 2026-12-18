/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.EffectsDefs

@[expose] public noncomputable section
namespace OSWitness.Linux.B1Witness
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- mmap's arguments: `A`, one page, `PROT_READ|PROT_WRITE`, `MAP_PRIVATE|MAP_ANONYMOUS`. -/
def anonArgs (A : VA) : Fin 6 → BitVec 64 := fun j =>
  if j = 0 then A else if j = 1 then 4096#64 else if j = 2 then 3#64 else if j = 3 then 0x22#64
  else 0#64

/-- Arguments `addr, len, prot` (the rest 0). -/
def rangeArgs (A L P : BitVec 64) : Fin 6 → BitVec 64 := fun j =>
  if j = 0 then A else if j = 1 then L else if j = 2 then P else 0#64

end OSWitness.Linux.B1Witness
end
