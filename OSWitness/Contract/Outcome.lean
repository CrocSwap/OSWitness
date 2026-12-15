/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Machine.Boundary
/-!
# Event outcomes and terminations (DESIGN §5, C8). Definitions only.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- A signal number (the OS instance fixes the range and names). -/
structure Signal where
  num : Nat
  deriving DecidableEq

/-- C8: how a process ends. -/
inductive Termination where
  | exited (code : UInt8)
  | killed (sig : Signal) (core : Bool)

/-- The result of one kernel event for the current thread. -/
inductive EventOutcome (K : Type) where
  /-- Return to EL0 at `t` (an exact `Resume`), with the new kernel state. -/
  | resume (t : State) (k' : K)
  /-- The thread parks inside the kernel. -/
  | block (k' : K)
  | terminal (o : Termination)

end OSWitness.Contract
end
