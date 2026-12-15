/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Family.ProvidedLaws
public import OSWitness.Contract.Laws
/-!
# Non-vacuity negatives of clause family Provided (A-F11, D1563)
-/
@[expose] public section
namespace OSWitness.Contract
open Sail ArmFull OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract}

/-- C5/E-2: a vvar update never writes a user-writable byte. -/
theorem vvar_not_writable (h : O.KernelRegionsVvar) {k : O.K} {va : VA}
    (hin : InBuffers (O.provided.kernelRegions k) va) :
    ∃ r, O.space.region k va = some r ∧ r.perms.write = false := by
  obtain ⟨r, hr, -, hw⟩ := (h k va).1 hin
  exact ⟨r, hr, hw⟩

end OSWitness.Contract
end
