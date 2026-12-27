/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.OutputDefs
/-!
# Observable output is changed only by output calls (burn-3 R3)

Derived from the generic `Event` and the output laws: every event other than an output call keeps
stdout and stderr. With `LaunchOutputEmpty`, the output of a run is exactly what its output calls
appended.
-/
@[expose] public section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract}

theorem deliverCore_keeps (h : O.StepsKeepOutput) {u : UserSide} {k : O.K} {tid : O.Tid}
    {sig : Signal} {forced : Bool} {o : EventOutcome O.K O.Tid}
    (d : O.DeliverCore u k tid sig forced o) : O.KeepsOutput k o := by
  intro k' hk
  rcases d with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, t, k'', hd, -, rfl⟩
  · cases hk
  · cases hk
  · cases hk; exact h.2.2.1 _ _ _ _ _ _ hd

theorem deliverOne_keeps (h : O.StepsKeepOutput) {u : UserSide} {k : O.K} {tid : O.Tid} {sig : Signal}
    {forced : Bool} {o : EventOutcome O.K O.Tid} (d : O.DeliverOne u k tid sig forced o) :
    O.KeepsOutput k o := by
  rcases d with ⟨-, k₁, u₁, hq, -, d⟩ | ⟨-, d⟩
  · intro k' hk
    rw [deliverCore_keeps h d k' hk]; exact h.2.2.2.2.2.2 _ _ _ _ hq
  · exact deliverCore_keeps h d

theorem deliver_keeps (h : O.StepsKeepOutput) {u : UserSide} {k : O.K} {tid : O.Tid} {sig : Signal}
    {forced : Bool} {o : EventOutcome O.K O.Tid} (d : O.Deliver u k tid sig forced o) :
    O.KeepsOutput k o := by
  induction d with
  | one d => exact deliverOne_keeps h d
  | more d _ _ ih => intro k' hk; rw [ih k' hk]; exact deliverOne_keeps h d _ rfl

theorem returnAs_keeps (h : O.StepsKeepOutput) {u : UserSide} {k : O.K} {tid : O.Tid}
    {o : EventOutcome O.K O.Tid} (r : O.ReturnAs u k tid o) : O.KeepsOutput k o := by
  rcases r with ⟨-, t, -, -, rfl⟩ | ⟨sig, -, d⟩
  · intro k' hk; cases hk; rfl
  · exact deliver_keeps h d

theorem switchFrom_keeps (h : O.StepsKeepOutput) {u : UserSide} {k : O.K} {tid : O.Tid}
    {o : EventOutcome O.K O.Tid} (r : O.SwitchFrom u k tid o) : O.KeepsOutput k o := by
  intro k' hk
  rcases r with rfl | ⟨tid', rr, -, -, -, ra⟩
  · cases hk; exact h.1 _ _ _
  · rw [returnAs_keeps h ra k' hk]; exact h.1 _ _ _

theorem returnToUser_keeps (h : O.StepsKeepOutput) {u : UserSide} {k : O.K} {tid : O.Tid}
    {o : EventOutcome O.K O.Tid} (r : O.ReturnToUser u k tid o) : O.KeepsOutput k o := by
  rcases r with r | r
  · exact returnAs_keeps h r
  · exact switchFrom_keeps h r

theorem callOutcome_keeps (h : O.StepsKeepOutput) {u : UserSide} {k : O.K} {tid : O.Tid}
    {res : CallResult O.K} {o : EventOutcome O.K O.Tid}
    (hres : ∀ e u', res = .done e u' → O.Output e.k' = O.Output k)
    (c : O.CallOutcome u k tid res o) : O.KeepsOutput k o := by
  cases res with
  | done e u' =>
    obtain ⟨-, -, -, r⟩ := c
    intro k' hk; rw [returnToUser_keeps h r k' hk]; exact hres e u' rfl
  | block key =>
    intro k' hk; rw [switchFrom_keeps h c k' hk]; exact h.2.1 _ _ _
  | restart kind ws u' =>
    obtain ⟨-, -, -, -, c⟩ := c
    rcases c with ⟨-, r⟩ | ⟨_, _, d⟩ | ⟨_, _, _, rfl⟩
    · exact returnToUser_keeps h r
    · exact deliver_keeps h d
    · intro k' hk; cases hk
  | terminal t =>
    intro k' hk; cases c; cases hk

theorem sigreturnEvent_keeps (h : O.StepsKeepOutput) {u : UserSide} {k : O.K} {tid : O.Tid}
    {o : EventOutcome O.K O.Tid} (ev : O.SigreturnEvent u k tid o) : O.KeepsOutput k o := by
  rcases ev with ⟨u', k', hs, r⟩ | ⟨-, d⟩
  · intro k'' hk; rw [returnToUser_keeps h r k'' hk]; exact h.2.2.2.2.2.1 _ _ _ _ _ hs
  · exact deliver_keeps h d

theorem svcEvent_keeps (h : O.StepsKeepOutput) (hr : O.RowsKeepOutput) {u : UserSide} {k : O.K}
    {tid : O.Tid} {o : EventOutcome O.K O.Tid} (hn : callNr u ∉ O.exits.outputCalls)
    (ev : O.SvcEvent u k tid o) : O.KeepsOutput k o := by
  have plain : ∀ (er : Ret) (u' : UserSide),
      O.CallOutcome u k tid (.done ⟨er, [], [], k, none⟩ u') o → O.KeepsOutput k o := fun er u' c =>
    callOutcome_keeps h (by intro e u'' he; cases he; rfl) c
  have rows : (if callNr u = O.calls.nrSigreturn then O.SigreturnEvent u k tid o else
      match O.calls.row (callNr u) with
      | some row => ∃ res, row ⟨callArgs u, u, k, tid⟩ res ∧ O.CallOutcome u k tid res o
      | none => ∃ u', O.CallOutcome u k tid (.done ⟨.err O.calls.enosys, [], [], k, none⟩ u') o) →
      O.KeepsOutput k o := by
    intro ev
    split at ev
    · exact sigreturnEvent_keeps h ev
    · split at ev
      · rename_i row hrow
        obtain ⟨res, hrow', c⟩ := ev
        refine callOutcome_keeps h ?_ c
        intro e u' he; subst he
        exact hr _ _ hrow hn _ _ _ hrow'
      · obtain ⟨u', c⟩ := ev; exact plain _ _ c
  unfold OSContract.SvcEvent at ev
  split at ev
  · exact rows ev
  · exact rows ev
  · obtain ⟨u', c⟩ := ev; exact plain _ _ c
  · intro k' hk; subst ev; cases hk
  · intro k' hk; subst ev; cases hk
  · intro k' hk; subst ev; cases hk
  · exact deliver_keeps h ev

theorem faultEvent_keeps (h : O.StepsKeepOutput) {ent : Entry} {u : UserSide} {k : O.K}
    {tid : O.Tid} {o : EventOutcome O.K O.Tid} (ev : O.FaultEvent ent u k tid o) :
    O.KeepsOutput k o := by
  obtain ⟨cls, -, ev⟩ := ev
  cases cls with
  | resolved =>
    obtain ⟨k', u', hres, -, -, -, r⟩ := ev
    intro k'' hk; rw [returnToUser_keeps h r k'' hk]; exact h.2.2.2.2.1 _ _ _ _ hres
  | emulated =>
    obtain ⟨v, -, r⟩ := ev; exact returnToUser_keeps h r
  | unresolved sig => exact deliver_keeps h ev
  | silent =>
    obtain ⟨u', k', hs, r⟩ := ev
    intro k'' hk; rw [returnToUser_keeps h r k'' hk]; exact h.2.2.2.1 _ _ _ _ _ hs

theorem asyncEvent_keeps (h : O.StepsKeepOutput) {ent : Entry} {u : UserSide} {k : O.K}
    {tid : O.Tid} {o : EventOutcome O.K O.Tid} (ev : O.AsyncEvent ent u k tid o) :
    O.KeepsOutput k o := by
  obtain ⟨cls, -, ev⟩ := ev
  cases cls with
  | resolved => exact ev.elim
  | emulated => exact ev.elim
  | unresolved sig => exact deliver_keeps h ev
  | silent =>
    obtain ⟨u', k', hs, r⟩ := ev
    intro k'' hk; rw [returnToUser_keeps h r k'' hk]; exact h.2.2.2.1 _ _ _ _ _ hs

/-- R3: an event that is not an output call keeps stdout and stderr. -/
theorem event_output_kept (L : O.Laws) {s t : State} {k : O.K} {tid : O.Tid}
    {o : EventOutcome O.K O.Tid}
    (hn : (entryOf s t).ec = 0x15#6 → callNr (userSide t) ∉ O.exits.outputCalls)
    (ev : O.Event s t k tid o) : O.KeepsOutput k o := by
  rcases ev with ⟨sig, -, rfl⟩ | ev
  · intro k' hk; cases hk
  · split at ev
    · split at ev
      · rename_i hsvc
        exact svcEvent_keeps L.stepsKeepOutput L.rowsKeepOutput (hn hsvc) ev
      · exact faultEvent_keeps L.stepsKeepOutput ev
    · exact asyncEvent_keeps L.stepsKeepOutput ev

end OSWitness.Contract
end
