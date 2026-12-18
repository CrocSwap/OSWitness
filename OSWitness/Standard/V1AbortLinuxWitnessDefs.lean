/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Event

@[expose] public noncomputable section
namespace OSWitness.Standard.V1AbortLinuxWitness
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- An EL0 data abort entry: a read of `0x1000`, returning to `0x400000`. -/
def dataAbortEntry : Entry :=
  { kind := .sync, ec := 0x24#6, esr := 0x92000007#64, far := 0x1000#64, svc := none,
    returnPC := 0x400000#64 }

/-- An IRQ entry. -/
def irqEntry : Entry :=
  { kind := .irq, ec := 0#6, esr := 0#64, far := 0#64, svc := none, returnPC := 0x400000#64 }

/-- No seccomp filter. -/
def noFilter : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction :=
  fun _ _ _ => .allow

end OSWitness.Standard.V1AbortLinuxWitness
end
