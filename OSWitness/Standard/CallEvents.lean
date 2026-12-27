/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.StatementsDefs
/-! A terminal step is an exit, a seccomp kill or an external kill.
A thread fault alone has no terminal successor here. A call that isn't covered (`Termination.notCovered`, D4769) has no
step here either, nor has an `execve` that succeeds (`Termination.replaced`) or that fails after
Linux has given up the old program (SIGSEGV). Nothing is promised about them. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.Call
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Why a run ended, for the narrowed `Terminal` (design §2). -/
inductive EndCause where
  | exitCall
  | seccompKill
  | externalKill

/-- A thread state for callee contracts: running, or ended by a narrowed terminal event. -/
inductive CallSt (K : Type) where
  | running (k : K) (s : State)
  | ended (c : EndCause)

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)

/-- The kernel event of the entry `p → t` at kernel state `kp` ends the run, with cause `c`. -/
def TerminalEvent (p t : State) (kp : O.K) (tid : O.Tid) : EndCause → Prop
  | .exitCall => ∃ code, O.Event p t kp tid (.terminal (.exited code))
  | .seccompKill => ∃ o, O.Event p t kp tid (.terminal o) ∧ (entryOf p t).kind = .sync ∧
      (entryOf p t).ec = 0x15#6 ∧
      (O.calls.seccomp kp (callNr (userSide t)) (callArgs (userSide t)) = .killThread ∨
       O.calls.seccomp kp (callNr (userSide t)) (callArgs (userSide t)) = .killProcess ∨
       ∃ sig, O.calls.seccomp kp (callNr (userSide t)) (callArgs (userSide t)) = .killBySignal sig)
  | .externalKill => ∃ sig, O.exits.externalKill kp sig ∧
      O.Event p t kp tid (.terminal (O.killedBy sig))

/-- The callee-contract step of thread `tid`: an own step between running states, or environment
steps then an entry whose event ends the run with a narrowed cause. -/
inductive CallStep (tid : O.Tid) : CallSt O.K → CallSt O.K → Prop
  | own {k s k' s'} : OwnStep O real D tid k s k' s' → CallStep tid (.running k s) (.running k' s')
  | term {k s kp p t} (c : EndCause) : EnvChain O D tid k s kp p → EntryStep real p t →
      TerminalEvent O p t kp tid c → CallStep tid (.running k s) (.ended c)

/-- The run has ended (narrowed causes only). -/
def Terminal {K : Type} : CallSt K → Prop
  | .running _ _ => False
  | .ended _ => True

end OSWitness.Standard.Call
end
