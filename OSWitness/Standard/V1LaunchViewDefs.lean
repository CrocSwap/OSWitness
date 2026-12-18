/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.StatementsDefs
public import OSWitness.Deploy.V1Defs

@[expose] public noncomputable section
namespace OSWitness.Standard.V1LaunchView
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- The run that starts thread `main` at `s` and stops there. -/
def launchRun (s : State) (k0 : O.K) (main : Nat) : RealRun where
  init := s.mem
  start := fun n => if n = main then some s else none
  states := fun _ => []
  output := O.Output k0

end OSWitness.Standard.V1LaunchView
end
