/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Rseq

@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- One kernel update of the rseq area at `area` leaves `rseq_cs` unchanged or writes `0`. -/
def RseqCsCleared (area : VA) (u u' : UserSide) : Prop :=
  readLE u'.mem (area + 8#64) 8 = readLE u.mem (area + 8#64) 8 ∨
    readLE u'.mem (area + 8#64) 8 = some 0

end OSWitness.Linux
end
