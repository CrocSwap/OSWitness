/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CallStep
/-!
# Facts of the callee-contract step instance (S1.2)

* `callStep_terminal_absorbing`: `Terminal` is absorbing (`SatisfiesSafeW`'s requirement on it).
* `callProj_mem`, `callContent_running`: the view reads content.
* `not_terminal_running`, `terminal_ended`: `Terminal` is exactly `ended` (non-vacuity both ways).
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.Call
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}

/-- `Terminal` is absorbing: an ended run has no step. -/
theorem callStep_terminal_absorbing {tid : O.Tid} {x y : CallSt O.K} (hx : Terminal x) :
    ¬ CallStep O real D tid x y := by
  intro h
  cases h with
  | own _ => exact hx
  | term _ _ _ _ => exact hx

theorem not_terminal_running (k : O.K) (s : State) : ¬ Terminal (CallSt.running k s) := id

theorem terminal_ended {K : Type} (c : EndCause) : Terminal (CallSt.ended (K := K) c) := trivial

theorem callProj_mem (k : O.K) (s : State) :
    (callProj O (.running k s)).mem = O.space.content k (userSide s) := rfl

theorem callContent_running (k : O.K) (s : State) :
    callContent O (.running k s) = O.space.content k (userSide s) := rfl

end OSWitness.Standard.Call
end
