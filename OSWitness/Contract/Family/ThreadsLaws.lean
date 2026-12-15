/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Spec
/-!
# Laws of clause family Threads (D1563). Definitions only; assembled in `OSContract.Laws`.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract)

/-- At every resume, the Sail key registers hold the resuming thread's keys (A-F3). -/
def OSContract.ResumeKeys : Prop :=
  ∀ s k tid, O.resumeInv s k tid → pacKeysOf s = O.threads.pacKeys k tid

end OSWitness.Contract
end
