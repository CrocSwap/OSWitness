/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.Statements
/-!
# The call view across kernel events and environment steps (Phase C M1b' J2, J3; D1746)

The function-card join (M1b') runs the card's step facts over the own steps of `SeqViewV1`. Between
two cycles of the call, the thread's own step may contain environment steps (`EnvChain`) and, in
place of a cycle, a kernel event that resumes the thread. This module proves, for every contract
and deployment, that these keep the call's view: the registers, the regions and the content on
the call's footprint.
- **J2** (`event_quiet`, `asyncEvent_quiet`, `faultEvent_quiet`): from a kernel state where the
  thread is `Quiet`, an event that is not an SVC and not an emulated fault ends in a termination, a
  block (some user side with the entry registers is quiet; J5' covers the resume after a block,
  which restores the saved registers), or a resume of the same thread whose user side keeps the
  entry user side's view on the footprint `F` (`ViewKept`), again `Quiet`. `Quiet` (on kernel states
  and user sides) is any predicate meeting `QuietLaws`: a delivered signal (forced, or deliverable)
  terminates or resumes with the view kept; a silent fault keeps the view; there is no peer thread;
  saves and resolutions keep `Quiet`. The Linux v1 instance (J4) discharges these from
  `Linux.AllBlockableBlocked` (D1759), every handled signal blocked (SEGV/BUS; a forced blocked
  signal resets to SIG_DFL), and rseq registered with no critical section (`F` excludes the rseq
  kernel fields). - **J3** (`envChain_keeps`): environment steps keep any invariant of `(k, s)` that
  one named environment step keeps and `SameRM` keeps.

Generic in the card invariant: J5' turns a kept view into the card's `I` (a function of the user
side and the configuration that `resumeInv` carries).
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract)

/-- The call's view kept from `(k, u)` to `(k', u')` on the footprint `F`: the registers, the
regions, and the content at every address of `F`. (`F` excludes what the kernel may write at a
boundary, e.g. the rseq kernel fields.) -/
def ViewKept (F : VA → Prop) (k : O.K) (u : UserSide) (k' : O.K) (u' : UserSide) : Prop :=
  u'.regs = u.regs ∧ (∀ va, O.space.region k' va = O.space.region k va) ∧
    (∀ va, F va → O.space.content k' u' va = O.space.content k u va)

theorem viewKept_refl (F : VA → Prop) (k : O.K) (u : UserSide) : ViewKept O F k u k u :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem viewKept_trans {F : VA → Prop} {k₁ k₂ k₃ : O.K} {u₁ u₂ u₃ : UserSide}
    (h₁ : ViewKept O F k₁ u₁ k₂ u₂) (h₂ : ViewKept O F k₂ u₂ k₃ u₃) : ViewKept O F k₁ u₁ k₃ u₃ :=
  ⟨h₂.1.trans h₁.1, fun va => (h₂.2.1 va).trans (h₁.2.1 va),
    fun va hF => (h₂.2.2 va hF).trans (h₁.2.2 va hF)⟩

/-- How a quiet event of thread `tid` from `(k, u)` ends: a termination, a block in a quiet kernel
state (`tid`'s registers saved), or a resume of `tid` with the view kept on `F`, again quiet. -/
def QuietOutcome (tid : O.Tid) (F : VA → Prop) (Quiet : O.K → UserSide → Prop) (k : O.K)
    (u : UserSide) (o : EventOutcome O.K O.Tid) : Prop :=
  (∃ e, o = .terminal e) ∨ (∃ k', o = .block k' ∧ Quiet k' u) ∨
    (∃ t k', o = .resume t tid k' ∧ ViewKept O F k u k' (userSide t) ∧ Quiet k' (userSide t))

/-- The laws a `Quiet` predicate on kernel states and user sides meets for thread `tid` and the
footprint `F`. -/
structure QuietLaws (tid : O.Tid) (F : VA → Prop) (Quiet : O.K → UserSide → Prop) : Prop where
  /-- A forced delivery, or one of a deliverable signal, terminates or resumes `tid` with the view
  kept, quiet. -/
  deliver : ∀ k u sig forced o, Quiet k u → (forced = true ∨ O.Deliverable k tid sig) →
    O.Deliver u k tid sig forced o →
    (∃ e, o = .terminal e) ∨
      (∃ t k', o = .resume t tid k' ∧ ViewKept O F k u k' (userSide t) ∧ Quiet k' (userSide t))
  /-- A silent fault keeps the view, quiet. -/
  silent : ∀ k u u' k', Quiet k u → O.faults.silent u k tid u' k' →
    ViewKept O F k u k' u' ∧ Quiet k' u'
  /-- `tid` is the only thread. -/
  noPeer : ∀ k u regs tid', Quiet k u →
    tid' ∈ O.threads.threads (O.threads.save k tid regs) → tid' = tid
  /-- Saving `tid`'s registers keeps it quiet. -/
  save : ∀ k u, Quiet k u → Quiet (O.threads.save k tid u.regs) u
  /-- A resolved fault (registers, regions and all content kept) keeps it quiet. -/
  resolve : ∀ ent k u k' u', Quiet k u → O.faults.resolve ent k tid k' → u'.regs = u.regs →
    (∀ va, O.space.region k' va = O.space.region k va) →
    (∀ va, O.space.content k' u' va = O.space.content k u va) → Quiet k' u'

/-- How an event of a quiet thread ends, allowing the blocked user side to be any `u'` that the
event's silent or resolved update produced (registers kept). -/
def QuietOutcome' (tid : O.Tid) (F : VA → Prop) (Quiet : O.K → UserSide → Prop) (k : O.K)
    (u : UserSide) (o : EventOutcome O.K O.Tid) : Prop :=
  (∃ e, o = .terminal e) ∨ (∃ k' u', o = .block k' ∧ u'.regs = u.regs ∧ Quiet k' u') ∨
    (∃ t k', o = .resume t tid k' ∧ ViewKept O F k u k' (userSide t) ∧ Quiet k' (userSide t))

variable {O} {tid : O.Tid} {F : VA → Prop} {Quiet : O.K → UserSide → Prop}

theorem returnAs_quiet (L : QuietLaws O tid F Quiet) {k : O.K} {u : UserSide}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k u) (h : O.ReturnAs u k tid o) :
    QuietOutcome O tid F Quiet k u o := by
  rcases h with ⟨_, t, hu, _, ho⟩ | ⟨sig, hdel, hd⟩
  · subst hu
    exact .inr (.inr ⟨t, k, ho, viewKept_refl O F k _, hq⟩)
  · rcases L.deliver k u sig false o hq (.inr hdel) hd with h | h
    · exact .inl h
    · exact .inr (.inr h)

theorem switchFrom_quiet (L : QuietLaws O tid F Quiet) {k : O.K} {u : UserSide}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k u) (h : O.SwitchFrom u k tid o) :
    QuietOutcome O tid F Quiet k u o := by
  rcases h with ho | ⟨tid', _, hne, hmem, _, _⟩
  · exact .inr (.inl ⟨_, ho, L.save k u hq⟩)
  · exact absurd (L.noPeer k u u.regs tid' hq hmem) hne

theorem returnToUser_quiet (L : QuietLaws O tid F Quiet) {k : O.K} {u : UserSide}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k u) (h : O.ReturnToUser u k tid o) :
    QuietOutcome O tid F Quiet k u o := by
  rcases h with h | h
  · exact returnAs_quiet L hq h
  · exact switchFrom_quiet L hq h

theorem deliver_quiet (L : QuietLaws O tid F Quiet) {k : O.K} {u : UserSide} {sig : Signal}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k u)
    (h : O.Deliver u k tid sig true o) : QuietOutcome O tid F Quiet k u o := by
  rcases L.deliver k u sig true o hq (.inl rfl) h with h | h
  · exact .inl h
  · exact .inr (.inr h)

theorem quietOutcome'_of {k : O.K} {u : UserSide} {o : EventOutcome O.K O.Tid}
    (h : QuietOutcome O tid F Quiet k u o) :
    QuietOutcome' O tid F Quiet k u o := by
  rcases h with h | ⟨k', ho, hq⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨k', u, ho, rfl, hq⟩)
  · exact .inr (.inr h)

theorem quietOutcome'_trans {k k' : O.K} {u u' : UserSide} {o : EventOutcome O.K O.Tid}
    (hv : ViewKept O F k u k' u') (h : QuietOutcome' O tid F Quiet k' u' o) :
    QuietOutcome' O tid F Quiet k u o := by
  rcases h with h | ⟨k'', u'', ho, hr, hq⟩ | ⟨t, k'', ho, hv', hq⟩
  · exact .inl h
  · exact .inr (.inl ⟨k'', u'', ho, hr.trans hv.1, hq⟩)
  · exact .inr (.inr ⟨t, k'', ho, viewKept_trans O hv hv', hq⟩)

/-- **J2, asynchronous entries.** -/
theorem asyncEvent_quiet (L : QuietLaws O tid F Quiet) {ent : Entry} {k : O.K} {u : UserSide}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k u) (h : O.AsyncEvent ent u k tid o) :
    QuietOutcome' O tid F Quiet k u o := by
  obtain ⟨cls, _, h⟩ := h
  cases cls with
  | resolved => exact h.elim
  | emulated => exact h.elim
  | unresolved sig => exact quietOutcome'_of (deliver_quiet L hq h)
  | silent =>
    obtain ⟨u', k', hs, h⟩ := h
    obtain ⟨hv, hq'⟩ := L.silent k u u' k' hq hs
    exact quietOutcome'_trans hv (quietOutcome'_of (returnToUser_quiet L hq' h))

/-- **J2, synchronous non-SVC entries** (faults), other than an emulated instruction. -/
theorem faultEvent_quiet (L : QuietLaws O tid F Quiet) {ent : Entry} {k : O.K} {u : UserSide}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k u) (hemu : ¬ O.faults.classify ent k tid .emulated)
    (h : O.FaultEvent ent u k tid o) : QuietOutcome' O tid F Quiet k u o := by
  obtain ⟨cls, hc, h⟩ := h
  cases cls with
  | resolved =>
    obtain ⟨k', u', hr, hregs, hreg, hcont, h⟩ := h
    have hq' := L.resolve ent k u k' u' hq hr hregs hreg hcont
    exact quietOutcome'_trans ⟨hregs, hreg, fun va _ => hcont va⟩
      (quietOutcome'_of (returnToUser_quiet L hq' h))
  | emulated => exact absurd hc hemu
  | unresolved sig => exact quietOutcome'_of (deliver_quiet L hq h)
  | silent =>
    obtain ⟨u', k', hs, h⟩ := h
    obtain ⟨hv, hq'⟩ := L.silent k u u' k' hq hs
    exact quietOutcome'_trans hv (quietOutcome'_of (returnToUser_quiet L hq' h))

/-- **J2.** A kernel event of a quiet thread that is not an SVC and not an emulated fault ends in
a termination, a block (`QuietOutcome'`: `.block k'` carries no user side; some user side `u'` with
the entry registers is quiet at `k'`), or a quiet resume of the same thread with
the entry view kept on `F`. -/
theorem event_quiet (L : QuietLaws O tid F Quiet) {s t : State} {k : O.K}
    {o : EventOutcome O.K O.Tid} (hq : Quiet k (userSide t))
    (hsvc : (entryOf s t).kind = .sync → (entryOf s t).ec ≠ 0x15#6)
    (hemu : ¬ O.faults.classify (entryOf s t) k tid .emulated) (h : O.Event s t k tid o) :
    QuietOutcome' O tid F Quiet k (userSide t) o := by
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
  | env hs he hr _ _ ih => exact ih (hstep _ _ _ _ (hsame _ _ _ hI hs) he hr)

end OSWitness.Standard
end
