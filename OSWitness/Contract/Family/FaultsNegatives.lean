/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Family.FaultsLaws
/-!
# Non-vacuity negatives of clause family Faults (A-F11, D1563)
-/
@[expose] public section
namespace OSWitness.Contract
open Sail ArmFull OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract}

/-- C1/C3: a fault on an address outside every region is never resolved. -/
theorem fault_outside_not_resolved (h : O.FaultsByRegion) {ent : Entry} {k : O.K} {tid : O.Tid}
    {va : VA} {acc : AccessKind} (fa : faultAccess ent = some (va, acc))
    (none : O.space.region k va = none) : ¬ O.faults.classify ent k tid .resolved := by
  intro res
  have hal := (h ent k tid va acc fa).1 res
  cases acc <;> obtain ⟨r, hr, -⟩ := hal <;> simp [none] at hr

end OSWitness.Contract
end
