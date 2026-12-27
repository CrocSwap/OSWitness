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

/-- C7 launch spec. Linux instance: `Linux/AuxvLaunch.lean` `linuxLaunch` (registers, `K`, auxv); its
`init` gives `LaunchShape` (`AuxvLaunchFacts.linuxLaunch_shape`). -/
structure LaunchSpec (K Tid : Type) where
  /-- The state after `execve`, with the initial kernel state and thread. -/
  init : State → K → Tid → Prop
  /-- The complete auxiliary vector the kernel writes (A-F8), as (type, value) pairs. -/
  auxv : K → List (Nat × BitVec 64)
  /-- PSTATE.DIT at launch (A-F3; a kernel-version field, DESIGN Q5). -/
  launchDit : BitVec 1
  /-- The values of PSTATE.SSBS that a launch may give. It can depend on the host (D4701). -/
  launchSsbs : BitVec 1 → Prop

end OSWitness.Contract
end
