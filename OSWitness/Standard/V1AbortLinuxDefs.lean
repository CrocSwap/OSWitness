/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Event

@[expose] public noncomputable section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- An EL0 abort's `ESR.EC`: an instruction abort (`0x20`) or a data abort (`0x24`) from a lower
Exception level. -/
def AbortEC (ec : BitVec 6) : Prop := ec = 0x20#6 ∨ ec = 0x24#6

end OSWitness.Standard
end
