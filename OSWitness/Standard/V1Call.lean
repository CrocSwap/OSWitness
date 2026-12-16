/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.Statements
/-!
# The call view across kernel events and environment steps (Phase C M1b' J2, J3; D1746)

The function-card join (M1b') runs the card's step facts over the own steps of `SeqViewV1`. Between
two cycles of the call, the thread's own step may contain environment steps (`EnvChain`) and, in
place of a cycle, a kernel event that resumes the thread. This module proves, for every contract
and deployment, that these keep the call's view: the registers, the regions and the content.
- **J2** (`event_quiet`, `asyncEvent_quiet`, `faultEvent_quiet`): from a kernel state where the
  thread is `Quiet`, an event that is not an SVC and not an emulated fault ends in a termination,
  a block, or a resume of the same thread whose user side keeps the entry user side's view
  (`ViewKept`), again `Quiet`. `Quiet` is any predicate meeting `QuietLaws`: a delivered signal
  terminates or resumes with the view kept; a silent fault keeps the view; there is no peer thread;
  saves and resolutions keep `Quiet`. The Linux v1 instance (J4) discharges these from
  `Linux.AllBlockableBlocked` (D1759) and no rseq registration after the seal.
- **J3** (`envChain_keeps`): environment steps keep any invariant of `(k, s)` that one named
  environment step keeps and `SameRM` keeps.

Generic in the card invariant: J5' turns a kept view into the card's `I` (a function of the user
side and the configuration that `resumeInv` carries).
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract)

/-- The call's view kept from `(k, u)` to `(k', u')`: the registers, the regions and the content. -/
def ViewKept (k : O.K) (u : UserSide) (k' : O.K) (u' : UserSide) : Prop :=
  u'.regs = u.regs ∧ (∀ va, O.space.region k' va = O.space.region k va) ∧
    (∀ va, O.space.content k' u' va = O.space.content k u va)

theorem viewKept_refl (k : O.K) (u : UserSide) : ViewKept O k u k u :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem viewKept_trans {k₁ k₂ k₃ : O.K} {u₁ u₂ u₃ : UserSide} (h₁ : ViewKept O k₁ u₁ k₂ u₂)
    (h₂ : ViewKept O k₂ u₂ k₃ u₃) : ViewKept O k₁ u₁ k₃ u₃ :=
  ⟨h₂.1.trans h₁.1, fun va => (h₂.2.1 va).trans (h₁.2.1 va),
    fun va => (h₂.2.2 va).trans (h₁.2.2 va)⟩

/-- How a quiet event of thread `tid` from `(k, u)` ends: a termination, a block in a quiet kernel
state, or a resume of `tid` with the view kept, in a quiet kernel state. -/
def QuietOutcome (tid : O.Tid) (Quiet : O.K → Prop) (k : O.K) (u : UserSide)
    (o : EventOutcome O.K O.Tid) : Prop :=
  (∃ e, o = .terminal e) ∨ (∃ k', o = .block k' ∧ Quiet k') ∨
    (∃ t k', o = .resume t tid k' ∧ ViewKept O k u k' (userSide t) ∧ Quiet k')

/-- The laws a `Quiet` predicate on kernel states meets for thread `tid`. -/
structure QuietLaws (tid : O.Tid) (Quiet : O.K → Prop) : Prop where
  /-- A delivery (forced or not) terminates, or resumes `tid` with the view kept. -/
  deliver : ∀ k u sig forced o, Quiet k → O.Deliver u k tid sig forced o →
    (∃ e, o = .terminal e) ∨
      (∃ t k', o = .resume t tid k' ∧ ViewKept O k u k' (userSide t) ∧ Quiet k')
  /-- A silent fault keeps the view. -/
  silent : ∀ k u u' k', Quiet k → O.faults.silent u k tid u' k' → ViewKept O k u k' u' ∧ Quiet k'
  /-- `tid` is the only thread. -/
  noPeer : ∀ k regs tid', Quiet k → tid' ∈ O.threads.threads (O.threads.save k tid regs) →
    tid' = tid
  /-- Saving `tid`'s registers keeps `Quiet`. -/
  save : ∀ k regs, Quiet k → Quiet (O.threads.save k tid regs)
  /-- A resolved fault keeps `Quiet`. -/
  resolve : ∀ ent k k', Quiet k → O.faults.resolve ent k tid k' → Quiet k'

variable {O} {tid : O.Tid} {Quiet : O.K → Prop}

theorem quietOutcome_trans {k k' : O.K} {u u' : UserSide} {o : EventOutcome O.K O.Tid}
    (hv : ViewKept O k u k' u') (h : QuietOutcome O tid Quiet k' u' o) :
    QuietOutcome O tid Quiet k u o := by
  rcases h with h | h | ⟨t, k'', ho, hv', hq⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨t, k'', ho, viewKept_trans O hv hv', hq⟩)

theorem returnAs_quiet (L : QuietLaws O tid Quiet) {k : O.K} {u : UserSide}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k) (h : O.ReturnAs u k tid o) :
    QuietOutcome O tid Quiet k u o := by
  rcases h with ⟨_, t, hu, _, ho⟩ | ⟨sig, _, hd⟩
  · subst hu
    exact .inr (.inr ⟨t, k, ho, viewKept_refl O k _, hq⟩)
  · rcases L.deliver k u sig false o hq hd with h | h
    · exact .inl h
    · exact .inr (.inr h)

theorem switchFrom_quiet (L : QuietLaws O tid Quiet) {k : O.K} {u : UserSide}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k) (h : O.SwitchFrom u k tid o) :
    QuietOutcome O tid Quiet k u o := by
  rcases h with ho | ⟨tid', _, hne, hmem, _, _⟩
  · exact .inr (.inl ⟨_, ho, L.save k u.regs hq⟩)
  · exact absurd (L.noPeer k u.regs tid' hq hmem) hne

theorem returnToUser_quiet (L : QuietLaws O tid Quiet) {k : O.K} {u : UserSide}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k) (h : O.ReturnToUser u k tid o) :
    QuietOutcome O tid Quiet k u o := by
  rcases h with h | h
  · exact returnAs_quiet L hq h
  · exact switchFrom_quiet L hq h

theorem deliver_quiet (L : QuietLaws O tid Quiet) {k : O.K} {u : UserSide} {sig : Signal}
    {forced : Bool} {o : EventOutcome O.K O.Tid} (hq : Quiet k)
    (h : O.Deliver u k tid sig forced o) :
    QuietOutcome O tid Quiet k u o := by
  rcases L.deliver k u sig forced o hq h with h | h
  · exact .inl h
  · exact .inr (.inr h)

/-- **J2, asynchronous entries.** -/
theorem asyncEvent_quiet (L : QuietLaws O tid Quiet) {ent : Entry} {k : O.K} {u : UserSide}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k) (h : O.AsyncEvent ent u k tid o) :
    QuietOutcome O tid Quiet k u o := by
  obtain ⟨cls, _, h⟩ := h
  cases cls with
  | resolved => exact h.elim
  | emulated => exact h.elim
  | unresolved sig => exact deliver_quiet L hq h
  | silent =>
    obtain ⟨u', k', hs, h⟩ := h
    obtain ⟨hv, hq'⟩ := L.silent k u u' k' hq hs
    exact quietOutcome_trans hv (returnToUser_quiet L hq' h)

/-- **J2, synchronous non-SVC entries** (faults), other than an emulated instruction. -/
theorem faultEvent_quiet (L : QuietLaws O tid Quiet) {ent : Entry} {k : O.K} {u : UserSide}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k) (hemu : ¬ O.faults.classify ent k tid .emulated)
    (h : O.FaultEvent ent u k tid o) : QuietOutcome O tid Quiet k u o := by
  obtain ⟨cls, hc, h⟩ := h
  cases cls with
  | resolved =>
    obtain ⟨k', u', hr, hregs, hreg, hcont, h⟩ := h
    exact quietOutcome_trans ⟨hregs, hreg, hcont⟩
      (returnToUser_quiet L (L.resolve ent k k' hq hr) h)
  | emulated => exact absurd hc hemu
  | unresolved sig => exact deliver_quiet L hq h
  | silent =>
    obtain ⟨u', k', hs, h⟩ := h
    obtain ⟨hv, hq'⟩ := L.silent k u u' k' hq hs
    exact quietOutcome_trans hv (returnToUser_quiet L hq' h)

/-- **J2.** A kernel event of a quiet thread that is not an SVC and not an emulated fault ends in
a termination, a quiet block, or a quiet resume of the same thread with the entry view kept. -/
theorem event_quiet (L : QuietLaws O tid Quiet) {s t : State} {k : O.K}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k)
    (hsvc : (entryOf s t).kind = .sync → (entryOf s t).ec ≠ 0x15#6)
    (hemu : ¬ O.faults.classify (entryOf s t) k tid .emulated) (h : O.Event s t k tid o) :
    QuietOutcome O tid Quiet k (userSide t) o := by
  rcases h with ⟨sig, _, ho⟩ | h
  · exact .inl ⟨_, ho⟩
  · split at h
    · rename_i hsync
      rw [if_neg (hsvc hsync)] at h
      exact faultEvent_quiet L hq hemu h
    · exact asyncEvent_quiet L hq h

/-- **J3.** Environment steps keep any invariant of `(k, s)` that `SameRM` keeps and that one named
environment step (which keeps the registers) keeps. -/
theorem envChain_keeps {D : DeploymentConstraints O} (I : O.K → State → Prop)
    (hsame : ∀ k s p, I k s → SameRM s p → I k p)
    (hstep : ∀ k q k₁ q', I k q → D.envEffects k tid (userSide q) k₁ (userSide q') →
      q'.regs = q.regs → I k₁ q')
    {k k' : O.K} {s p : State} (h : EnvChain O D tid k s k' p) (hI : I k s) : I k' p := by
  induction h with
  | done hs => exact hsame _ _ _ hI hs
  | env hs he hr _ ih => exact ih (hstep _ _ _ _ (hsame _ _ _ hI hs) he hr)

end OSWitness.Standard
end
