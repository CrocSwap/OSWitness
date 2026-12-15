/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Row
/-!
# Clause family C5. Kernel-provided user code and data. Definitions only (spine split, D1563).
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-! ## C5. Kernel-provided user code and data -/

/-- Phase A placeholder: `timeOK` and `kernelRegions` are free, and the image is not yet tied to
the mapping. TODO(C5, A-F2a/A-F4). -/
structure ProvidedCode (K : Type) where
  /-- The vDSO image, fixed per kernel build, and where it is mapped. -/
  vdsoImage : List (BitVec 8)
  vdsoBase : K → VA
  /-- Kernel-written, user read-only regions (vvar, rseq, ...). -/
  kernelRegions : K → List Buffer
  /-- The time contract on successive reads of the data pages, at kernel state `k` (D1654: the
  data pages are found from `k`, so the contract follows them when they move). -/
  timeOK : K → UserSide → UserSide → Prop

end OSWitness.Contract
end
