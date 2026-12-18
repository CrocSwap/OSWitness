/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.CallEvents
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

end OSWitness.Standard.Call
end
