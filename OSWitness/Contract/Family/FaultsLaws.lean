/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Spec
/-!
# Laws of clause family Faults (D1563). Definitions only; assembled in `OSContract.Laws`.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract)

/-- A data or instruction abort is resolved only inside a region that allows the access, and an
access the region set does not allow raises SIGSEGV (A-F1). -/
def OSContract.FaultsByRegion : Prop :=
  ∀ ent k tid va acc, faultAccess ent = some (va, acc) →
    (O.faults.classify ent k tid .resolved → O.space.Allows k va acc) ∧
    (¬ O.space.Allows k va acc → O.faults.classify ent k tid (.unresolved ⟨11⟩))

/-- A silent event changes the user side only by the thread's rseq update (A-F4). -/
def OSContract.SilentRseq : Prop :=
  ∀ u k tid u' k', O.faults.silent u k tid u' k' → RseqUpdate (O.threads.rseq k tid) u u'

end OSWitness.Contract
end
