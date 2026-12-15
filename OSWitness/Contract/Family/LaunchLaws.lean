/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Spec
/-!
# Laws of clause family Launch (D1563). Definitions only; assembled in `OSContract.Laws`.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract)

/-- The launch state: EL0 C0 shape, BTYPE clear, the launch DIT/SSBS, the thread's keys (A-F3). -/
def OSContract.LaunchShape : Prop :=
  ∀ s k tid, O.launch.init s k tid →
    ResumeBase s ∧ s.regs.PSTATE.BTYPE = 0#2 ∧ s.regs.PSTATE.DIT = O.launch.launchDit ∧
    s.regs.PSTATE.SSBS = O.launch.launchSsbs ∧ pacKeysOf s = O.threads.pacKeys k tid

end OSWitness.Contract
end
