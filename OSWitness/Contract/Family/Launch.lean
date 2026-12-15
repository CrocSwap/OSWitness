/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Row
/-!
# Clause family C7. Launch. Definitions only (spine split, D1563).
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-! ## C7. Launch -/

/-- Phase A placeholder: `init` is free beyond `LaunchShape` and `LaunchOutputEmpty`. TODO(C7,
A-F3/A-F8): the auxv content (`Linux.AuxvComplete`), the initial mappings and register content. -/
structure LaunchSpec (K Tid : Type) where
  /-- The state after `execve`, with the initial kernel state and thread. -/
  init : State → K → Tid → Prop
  /-- The complete auxiliary vector the kernel writes (A-F8), as (type, value) pairs. -/
  auxv : K → List (Nat × BitVec 64)
  /-- PSTATE.DIT and PSTATE.SSBS at launch (A-F3; a kernel-version field, DESIGN Q5). -/
  launchDit : BitVec 1
  launchSsbs : BitVec 1

end OSWitness.Contract
end
