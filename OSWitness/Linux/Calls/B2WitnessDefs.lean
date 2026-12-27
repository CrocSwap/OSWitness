/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Fd

@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The modelled B2 calls whose rows may change `written`. -/
def b2OutputCalls : List Nat := [nrIoctl, nrWrite, nrWritev]

/-! Witnesses and helpers live in `OSWitness.Linux.B2Witness` (G-exec: no public name clashes). -/

end OSWitness.Linux
end
