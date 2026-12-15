/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Row
public import OSWitness.Contract.SpaceDefs
public import OSWitness.Contract.Family.Faults
public import OSWitness.Contract.Family.Signals
public import OSWitness.Contract.Family.Provided
public import OSWitness.Contract.Family.Threads
public import OSWitness.Contract.Family.Launch
public import OSWitness.Contract.Family.Exits
/-!
# The spine: C0 and `OSContract` (DESIGN §5). Definitions only.

The clause families' structures live in `Contract/Family/*` (D1563), so each can be frozen on
its own.

`K` is ghost state threaded through a run (D1541), owned by the contract; no field derives it
from, or chooses it for, a `State`. Every user-side quantity is a view of the `State`.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-! ## C0. Standing invariant at every EL0 resume -/

/-- The generic part of C0: EL0, AArch64, no single step. -/
def ResumeBase (s : State) : Prop :=
  s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧ s.regs.PSTATE.SS = 0#1

/-! ## The contract -/

structure OSContract where
  K : Type
  Tid : Type
  launch : LaunchSpec K Tid
  resumeInv : State → K → Tid → Prop
  /-- The instance's kernel-state invariant (Doug D1602). It holds at launch and is kept by every
  event, ghost step and residency change (`InvLaunch`, `InvEvent`, `InvGhost`, `InvResidency`).
  The laws that are really properties of reachable states (`KernelRegionsVvar`,
  `FootprintsDisjoint`) are stated only for states satisfying it. -/
  inv : K → Prop
  space : AddrSpaceSpec K
  calls : CallTable K Tid
  faults : FaultSpec K Tid
  signals : SignalSpec K Tid
  provided : ProvidedCode K
  threads : ThreadSpec K Tid
  exits : ExitSpec K

end OSWitness.Contract
end
