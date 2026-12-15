/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Family.LaunchLaws
/-!
# Non-vacuity negatives of clause family Launch (A-F11, D1563)
-/
@[expose] public section
namespace OSWitness.Contract
open Sail ArmFull OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract}

/-- C7: no launch state has BTYPE set. -/
theorem launch_btype (h : O.LaunchShape) {s : State} {k : O.K} {tid : O.Tid}
    (l : O.launch.init s k tid) : s.regs.PSTATE.BTYPE ≠ 1#2 := by
  rw [(h s k tid l).2.1]; decide

end OSWitness.Contract
end
