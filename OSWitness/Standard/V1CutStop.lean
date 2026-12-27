/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutView
public import OSWitness.Standard.CallEvents

/-! Endpoints of finite prefixes. `Stop`, `Endpoint` and `EndpointF` are part of the
premise (`Deploy.Premise`, Doug D2642 F3). This module narrows a stop to a call ending (F5). -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false


variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {tid : O.Tid} {k l : O.K} {s p q : State} {x : RealRun} {z : Stop}

variable {effects : O.K → O.Tid → Stop → Prop}

/-- Exactly the output part of erasure to the last live record. -/
theorem _root_.OSWitness.Deploy.Endpoint.eraseOutput (e : Endpoint O real tid effects k s x (some z)) :
    O.Output k = x.output ↔ O.Output k = z.output := by
  rw [e.2.2.2.2]

theorem chain_end (chain : EnvChain O D tid k s l p) (eq : SameRM p q) :
    EnvChain O D tid k s l q := by
  induction chain with
  | done hp => exact .done ⟨hp.1.trans eq.1, hp.2.trans eq.2⟩
  | env h₁ h₂ h₃ h₄ _ ih => exact .env h₁ h₂ h₃ h₄ (ih eq)
  | arrive h₁ h₂ _ ih => exact .arrive h₁ h₂ (ih eq)

def StopCause.ofEnd : Call.EndCause → StopCause
  | .exitCall => .exitCall
  | .seccompKill => .seccompKill
  | .externalKill => .externalKill

/-- Narrow the observed stop to a call ending (Doug D2642 F5). Each branch needs the recorded
cause. The seccomp branch also needs the entry of this stop, a synchronous SVC and the actual
`SvcEvent` with the observed reason. A matching seccomp decision alone does not attribute the
stop. -/
def Narrow (O : OSContract) (k : O.K) (tid : O.Tid) (z : Stop) (t : State) :
    Call.EndCause → Prop
  | .exitCall => z.cause = .exitCall ∧ ∃ code, z.reason = .exited code
  | .seccompKill => z.cause = .seccompKill ∧ z.via = .entry t ∧ SvcEntry z.pre t ∧
      O.SvcEvent (userSide t) k tid (.terminal z.reason) ∧
      (O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killThread ∨
       O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killProcess ∨
       ∃ sig, O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killBySignal sig)
  | .externalKill => z.cause = .externalKill ∧
      ∃ sig, O.exits.externalKill k sig ∧ z.reason = O.killedBy sig

theorem Narrow.cause {k : O.K} {t : State} :
    ∀ {c : Call.EndCause}, Narrow O k tid z t c → z.cause = StopCause.ofEnd c
  | .exitCall, h => h.1
  | .seccompKill, h => h.1
  | .externalKill, h => h.1

/-- Fixed test. A stop that says "replaced", as its cause or as its reason, is none of the endings of `Narrow`. -/
theorem Narrow.not_replaced {k : O.K} {t : State} {c : Call.EndCause} (h : Narrow O k tid z t c) :
    z.cause ≠ .replaced ∧ ∀ path argv envp, z.reason ≠ .replaced path argv envp := by
  refine ⟨fun e => ?_, fun path argv envp hr => ?_⟩
  · have hc := Narrow.cause h
    rw [e] at hc
    cases c <;> cases hc
  · cases c with
    | exitCall => obtain ⟨-, _, h⟩ := h; rw [hr] at h; cases h
    | externalKill => obtain ⟨-, _, -, h⟩ := h; rw [hr] at h; cases h
    | seccompKill =>
      obtain ⟨-, -, -, he, hs⟩ := h
      rw [hr] at he
      unfold OSContract.SvcEvent at he
      rcases hs with hs | hs | ⟨_, hs⟩ <;> rw [hs] at he <;> cases he

/-- Fixed test. When a program starts another one in its place, Linux may still write a word of the terminal footprint, for
example a robust futex: with such a word added to its writes the stop still fulfils the law. -/
theorem replaced_word {termFP : O.K → O.Tid → Nat → Prop} {k : O.K} (h : TerminalLaw O termFP k tid z)
    (c : z.cause = .replaced) {p : Nat} (hp : termFP k tid p) :
    TerminalLaw O termFP k tid { z with writes := fun q => q = p ∨ z.writes q } := by
  obtain ⟨out, inside, cause⟩ := h
  refine ⟨out, fun q hq => hq.elim (fun e => e ▸ hp) (inside q), ?_⟩
  unfold CauseOK at cause ⊢
  simp only [c] at cause ⊢
  exact cause

/-- Fixed test. A byte outside the terminal footprint is as before, also when the program starts another one. -/
theorem replaced_elsewhere {termFP : O.K → O.Tid → Nat → Prop} {k : O.K}
    (h : EndpointF O real termFP tid k s x (some z)) {p : Nat} (hp : ¬ termFP k tid p) :
    z.finalMem[p]? = z.pre.mem[p]? :=
  h.1.2.2.2.1 p fun w => hp (h.2.2.1 p w)

theorem StopCause.ofEnd_inj :
    ∀ {c c' : Call.EndCause}, StopCause.ofEnd c = StopCause.ofEnd c' → c = c'
  | .exitCall, .exitCall, _ => rfl
  | .seccompKill, .seccompKill, _ => rfl
  | .externalKill, .externalKill, _ => rfl

/-- F5 control: one stop has at most one narrowed cause. A concurrent external kill and a
seccomp decision on the same stop cannot both be attributed. -/
theorem Narrow.unique {k : O.K} {t : State} {c c' : Call.EndCause}
    (h : Narrow O k tid z t c) (h' : Narrow O k tid z t c') : c = c' :=
  StopCause.ofEnd_inj ((Narrow.cause h).symm.trans (Narrow.cause h'))

/-- A terminal entry reaches the existing call semantics only when the
cause satisfies the narrower predicate. An arbitrary fatal event does
not by itself supply this premise. -/
theorem _root_.OSWitness.Deploy.Endpoint.call {t : State} {c : Call.EndCause}
    (e : Endpoint O real tid effects l p x (some z))
    (chain : EnvChain O D tid k s l p) (via : z.via = .entry t)
    (narrow : Narrow O l tid z t c) :
    Call.CallStep O real D tid (.running k s) (.ended c) := by
  have hc := e.2.1
  rw [Stop.Admitted, via] at hc
  refine .term c (chain_end chain e.1) hc.1 ?_
  have ev := hc.2
  cases c with
  | exitCall =>
    obtain ⟨_, code, eq⟩ := narrow
    rw [eq] at ev
    exact ⟨code, ev⟩
  | seccompKill => exact ⟨z.reason, ev, narrow.2.2.1.1, narrow.2.2.1.2, narrow.2.2.2.2⟩
  | externalKill =>
    obtain ⟨_, sig, hs, eq⟩ := narrow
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
