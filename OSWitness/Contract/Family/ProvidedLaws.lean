/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Spec
/-!
# Laws of clause family Provided (D1563). Definitions only; assembled in `OSContract.Laws`.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract)

/-- E-2: the kernel-updated regions are exactly the vvar- and kernel-written-backed regions, and
none is user-writable. -/
def OSContract.KernelRegionsVvar : Prop :=
  ∀ k va, InBuffers (O.provided.kernelRegions k) va ↔
    ∃ r, O.space.region k va = some r ∧ (r.backing = .vvar ∨ ∃ n, r.backing = .kernelWritten n) ∧
      r.perms.write = false

end OSWitness.Contract
end
