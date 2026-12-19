/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutView
public import OSWitness.Standard.CallEvents

/-! Endpoints of finite prefixes. A terminal receipt is separate from the
live list. The kernel outcome has no post record, so the final effects and
output must be observed independently. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false


inductive StopSource where
  | entry (t : State)
  | wake (saved restored : UserRegs)
  | external (sig : Signal)

structure Stop where
  pre : State
  via : StopSource
  reason : Termination
  finalMem : PhysMem
  writes : Nat → Prop
  output : List (BitVec 8) × List (BitVec 8)

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {tid : O.Tid} {k l : O.K} {s p q : State} {x : RealRun} {z : Stop}

/-- The external branch checks only the admitted cause. Occurrence and
effects of an independent kill (including during a park) require the
external receipt. This branch gives no EntryStep or CallStep. -/
def Stop.cause (O : OSContract) (real : Type) [SailReal real] (tid : O.Tid)
    (k : O.K) (z : Stop) : Prop :=
  match z.via with
  | .entry t => EntryStep real z.pre t ∧ O.Event z.pre t k tid (.terminal z.reason)
  | .wake r r' =>
    z.pre.regs.PSTATE.EL ≠ 0#2 ∧ O.threads.saved k tid = some r ∧ WakeRegs r r' ∧
      O.ReturnAs ⟨r', (userSide z.pre).map, (userSide z.pre).mem⟩ k tid (.terminal z.reason)
  | .external sig => O.exits.externalKill k sig ∧ z.reason = O.killedBy sig

/-- The deployment supplies the local terminal effect law, including
attribution of the outcome, footprint and final bytes. The outside-write
frame is explicit even for a stop with no successor. -/
def Endpoint (O : OSContract) (real : Type) [SailReal real] (tid : O.Tid)
    (effects : O.K → O.Tid → Stop → Prop) (k : O.K) (s : State) (x : RealRun) :
    Option Stop → Prop
  | none => O.Output k = x.output
  | some z => SameRM s z.pre ∧ z.cause O real tid k ∧ effects k tid z ∧
      (∀ a, ¬ z.writes a → z.finalMem[a]? = z.pre.mem[a]?) ∧ z.output = x.output

variable {effects : O.K → O.Tid → Stop → Prop}

/-- Exactly the output part of erasure to the last live record. -/
theorem Endpoint.eraseOutput (e : Endpoint O real tid effects k s x (some z)) :
    O.Output k = x.output ↔ O.Output k = z.output := by
  rw [e.2.2.2.2]

theorem chain_end (chain : EnvChain O D tid k s l p) (eq : SameRM p q) :
    EnvChain O D tid k s l q := by
  induction chain with
  | done hp => exact .done ⟨hp.1.trans eq.1, hp.2.trans eq.2⟩
  | env h₁ h₂ h₃ h₄ _ ih => exact .env h₁ h₂ h₃ h₄ (ih eq)

/-- Narrow the observed reason itself, even for a nondeterministic Event. -/
def Narrow (O : OSContract) (k : O.K) (z : Stop) (t : State) : Call.EndCause → Prop
  | .exitCall => ∃ code, z.reason = .exited code
  | .seccompKill => (entryOf z.pre t).kind = .sync ∧ (entryOf z.pre t).ec = 0x15#6 ∧
      (O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killThread ∨
       O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killProcess)
  | .externalKill => ∃ sig, O.exits.externalKill k sig ∧ z.reason = O.killedBy sig

/-- A terminal entry reaches the existing call semantics only when the
cause satisfies the narrower predicate. An arbitrary fatal event does
not by itself supply this premise. -/
theorem Endpoint.call {t : State} {c : Call.EndCause}
    (e : Endpoint O real tid effects l p x (some z))
    (chain : EnvChain O D tid k s l p) (via : z.via = .entry t)
    (narrow : Narrow O l z t c) :
    Call.CallStep O real D tid (.running k s) (.ended c) := by
  have hc := e.2.1
  rw [Stop.cause, via] at hc
  refine .term c (chain_end chain e.1) hc.1 ?_
  have ev := hc.2
  cases c with
  | exitCall =>
    obtain ⟨code, eq⟩ := narrow
    rw [eq] at ev
    exact ⟨code, ev⟩
  | seccompKill => exact ⟨z.reason, ev, narrow⟩
  | externalKill =>
    obtain ⟨sig, hs, eq⟩ := narrow
    rw [eq] at ev
    exact ⟨sig, hs, ev⟩

/-- A repark with identical state and kernel record has a stuttering
OwnStep. A deployment erasing one must also account for its observations.
WakeStep in the raw SC list requires an actual return. -/
theorem repark (h : p.regs.PSTATE.EL ≠ 0#2) {r : UserRegs}
    (saved : O.threads.saved k tid = some r) : OwnStep O real D tid k p k p :=
  ⟨k, p, .done ⟨rfl, rfl⟩, .inr (.inr (.inr ⟨h, r, saved, .inr ⟨rfl, rfl⟩⟩))⟩

end OSWitness.Standard.V1ProcessFrame
end
