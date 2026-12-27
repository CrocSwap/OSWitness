/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Effects
public import OSWitness.Contract.Output
/-!
# Non-vacuity of the generic clauses (DESIGN §13 A-F11)

Each lemma names a user-visible outcome that no `K` admits under a contract's laws. Shape lemmas
only. The env-effect negative is in `Deploy/Negatives`. Families whose content lives in OS rows (C4 signals, C6 threads, C8 exits) get their negatives
with those rows: `Linux/Calls/*Facts`.
-/
@[expose] public section
namespace OSWitness.Contract
open Sail ArmFull OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract}

/-- C0: no resume lands outside EL0. -/
theorem resume_not_el1 (h : O.ResumeShape) {s : State} {k : O.K} {tid : O.Tid}
    (r : O.resumeInv s k tid) : s.regs.PSTATE.EL ≠ 1#2 := by
  rw [(h s k tid r).1.1]; decide

/-- C2 frame: no framed call changes X1. -/
theorem framed_keeps_x1 {K : Type} {e : CallEffect K} {u u' : UserSide} (h : e.Framed u u') :
    u'.regs.gpr 1 = u.regs.gpr 1 := by
  rw [CallEffect.framed_regs h]; simp [Ret.regs]

/-- C2 template: `opaqueRead` never reports more bytes than the length argument. -/
theorem opaqueRead_not_over {K Tid : Type} {buf len : Fin 6} {fd : K → K → Prop}
    {i : CallInput K Tid} {e : CallEffect K} {u' : UserSide} {n : BitVec 64}
    (h : e.ret = .ok n) (over : (i.args len).toNat < n.toNat) :
    ¬ opaqueRead buf len fd i (.done e u') := by
  intro hr
  obtain ⟨e', u'', heq, -, -, -, hm⟩ := hr
  cases heq
  rw [h] at hm
  omega

/-- A-F4: an rseq update never changes X0. -/
theorem rseq_keeps_x0 {reg : Option RseqReg} {u u' : UserSide} (h : RseqUpdate reg u u') :
    u'.regs.gpr 0 = u.regs.gpr 0 := by
  unfold RseqUpdate at h
  split at h
  · rw [h]
  · obtain ⟨-, -, -, hr⟩ := h
    split at hr
    · split at hr
      · rcases hr with hr | hr <;> rw [hr]
      · rw [hr]
    · rw [hr]

/-- R2: a blocked call that is not an output call never changes the output. -/
theorem block_keeps_output (h : O.StepsKeepOutput) {u : UserSide} {k : O.K} {tid : O.Tid}
    {key : BitVec 64} {o : EventOutcome O.K O.Tid} (c : O.CallOutcome u k tid (.block key) o) :
    O.KeepsOutput k o :=
  callOutcome_keeps h (by intro e u' he; cases he) c

/-- D1568/F1: residency changes are allowed during a call, but a framed call never changes the
permissions (or PA, attributes) of a page present before and after it outside its `mapEdits` (up to
top-byte aliases, D2475). -/
theorem framed_keeps_perms {K : Type} {e : CallEffect K} {u u' : UserSide} (h : e.Framed u u')
    {va : VA} (hva : ¬ InBuffersT e.mapEdits va) {m m' : MapEntry} (hm : u.map va = some m)
    (hm' : u'.map va = some m') : m'.perms = m.perms ∧ m'.pa = m.pa := by
  rcases h.2.2.2 va hva with h0 | h0 | ⟨e1, e2, h1, h2, hs⟩
  · rw [hm] at h0; cases h0
  · rw [hm'] at h0; cases h0
  · rw [hm] at h1; rw [hm'] at h2; cases h1; cases h2; exact ⟨hs.2.1, hs.1⟩

/-- D1568/F1: a call never changes the region set outside its `mapEdits`. -/
theorem call_keeps_regions {K : Type} {sp : AddrSpaceSpec K} {k : K} {e : CallEffect K}
    (h : sp.RegionsConfined k e) {va : VA} (hva : ¬ InBuffersT e.mapEdits va) :
    sp.region e.k' va = sp.region k va := h va hva

/-- C2/R1: a seccomp kill never resumes. -/
theorem seccompKill_no_resume {u : UserSide} {k : O.K} {tid : O.Tid} {t : State} {tid' : O.Tid}
    {k' : O.K} (hk : O.calls.seccomp k (callNr u) (callArgs u) = .killProcess) :
    ¬ O.SvcEvent u k tid (.resume t tid' k') := by
  unfold OSContract.SvcEvent; rw [hk]; intro h; cases h

/-- A-F7 rely from guarantee: one EL0 cycle of a peer `tid' ≠ tid` that meets its cycle guarantee is a
`PeerWrite` for `tid` (same registers and mappings for `tid`, memory as the peer left it). -/
theorem peerWrite_of_guarantee {k : O.K} {tid tid' : O.Tid}
    (hne : tid' ≠ tid) {s s' : State} (g : O.CycleGuarantee k tid' s s')
    {u : UserSide} (hu : u.mem = userMem s) :
    O.PeerWrite k tid u { u with mem := userMem s' } := by
  refine ⟨rfl, rfl, fun va ne => ?_⟩
  rw [hu] at ne
  rcases g.1 va ne with h | h
  · exact Or.inr ⟨tid', hne, h⟩
  · exact Or.inl h

/-- A-F7c: a thread never declares a location in another thread's footprint. -/
theorem declare_not_peer (h : O.FootprintsDisjoint) {k : O.K} (hi : O.inv k) {tid tid' : O.Tid}
    {bs : List Buffer} (own : ∀ va, InBuffers bs va → O.threads.footprint k tid va)
    (hne : tid' ≠ tid) {va : VA} (hin : InBuffers bs va) : ¬ O.threads.footprint k tid' va :=
  h.1 k hi tid tid' va (Ne.symm hne) (own va hin)


/-! ## D1596 re-freeze -/

/-- C4 (D1596): in this model, a forced signal that is blocked, with a terminating default, always
ends the process by that signal: no handler entry, no frame-failure SIGSEGV. Linux can differ from
the model when an older fault signal is still queued: see the note at `OSContract.Deliver`. -/
theorem deliver_forced_blocked_kills {u : UserSide} {k : O.K} {tid : O.Tid} {sig : Signal}
    {o : EventOutcome O.K O.Tid} (hb : O.signals.blocked k tid sig)
    (ht : O.signals.defaultAction sig = .terminate) (d : O.Deliver u k tid sig true o) :
    o = .terminal (O.killedBy sig) := by
  have hk : O.DefaultKills k tid sig true := ⟨Or.inr ⟨rfl, Or.inl hb⟩, Or.inl ht⟩
  have one : ∀ {o}, O.DeliverOne u k tid sig true o → o = .terminal (O.killedBy sig) := by
    rintro o (⟨hc, -⟩ | ⟨-, d⟩)
    · exact (hc.2.1 hk).elim
    rcases d with ⟨-, rfl⟩ | ⟨hn, -⟩ | ⟨hn, -⟩
    · rfl
    · exact (hn hk).elim
    · exact (hn hk).elim
  cases d with
  | one d => exact one d
  | more d => cases one d

/-- C3 (D1596): an asynchronous entry is never resolved or emulated: its class is silent or a
forced signal. -/
theorem asyncEvent_class {ent : Entry} {u : UserSide} {k : O.K} {tid : O.Tid}
    {o : EventOutcome O.K O.Tid} (ev : O.AsyncEvent ent u k tid o) :
    ∃ cls, O.faults.classify ent k tid cls ∧ (cls = .silent ∨ ∃ sig, cls = .unresolved sig) := by
  obtain ⟨cls, hc, ev⟩ := ev
  cases cls with
  | resolved => exact ev.elim
  | emulated => exact ev.elim
  | unresolved sig => exact ⟨_, hc, Or.inr ⟨sig, rfl⟩⟩
  | silent => exact ⟨_, hc, Or.inl rfl⟩

/-- C0 (D1596): the four lower-EL vector entries give the four kinds; a stale ESR is never read for
an IRQ. -/
theorem entryKindOf_vectors :
    entryKindOf 0x400#64 = .sync ∧ entryKindOf 0x480#64 = .irq ∧ entryKindOf 0x500#64 = .fiq ∧
      entryKindOf 0x580#64 = .serror ∧ entryKindOf 0xffff800010000480#64 = .irq := by
  decide

/-- C2 (D1596): an interrupted call changes no register before it is restarted or returns EINTR:
the restarted SVC sees the same arguments. -/
theorem restart_regs_kept {u : UserSide} {k : O.K} {tid : O.Tid} {kind : RestartKind}
    {ws : List Buffer} {u' : UserSide} {o : EventOutcome O.K O.Tid}
    (c : O.CallOutcome u k tid (.restart kind ws u') o) : u'.regs = u.regs := c.1

/-- C4 (D1598): a signal return whose frame admits no restore ends in the forced `frameFailSig`
delivery, never in a resume at a made-up user side. -/
theorem sigreturn_bad_frame {u : UserSide} {k : O.K} {tid : O.Tid} {o : EventOutcome O.K O.Tid}
    (hno : ¬ ∃ u' k', O.signals.sigreturn u k tid u' k') (ev : O.SigreturnEvent u k tid o) :
    O.Deliver u k tid O.signals.frameFailSig true o := by
  rcases ev with ⟨u', k', hs, -⟩ | ⟨-, d⟩
  · exact (hno ⟨u', k', hs⟩).elim
  · exact d

/-- C4 (F11), one attempt (`DeliverOne`): a failed handler frame for a signal other than `frameFailSig` does not kill at once:
when the forced `frameFailSig` is not default-killing and its own frame fits, the outcome is that
signal's handler entry, after `sig` is consumed and from the partly written user side (Linux:
SIGBUS frame fails, the SIGSEGV handler runs, and SIGBUS is no longer pending). -/
theorem deliver_frameFail_not_immediate {u : UserSide} {k : O.K} {tid : O.Tid} {sig : Signal}
    {forced : Bool} {o : EventOutcome O.K O.Tid} (hs : sig ≠ O.signals.frameFailSig)
    (hnk : ¬ O.DefaultKills k tid sig forced) (hf : O.signals.frameFails u k tid sig)
    (hnk2 : ∀ k₁, O.signals.dequeue k tid sig k₁ → ¬ O.DefaultKills k₁ tid O.signals.frameFailSig true)
    (hfits : ∀ k₁ u₁, O.signals.dequeue k tid sig k₁ → O.signals.frameFailWrites u k tid sig u₁ →
      ¬ O.signals.frameFails u₁ k₁ tid O.signals.frameFailSig)
    (d : O.DeliverOne u k tid sig forced o) :
    ∃ k₁ u₁ t k', O.signals.dequeue k tid sig k₁ ∧ O.signals.frameFailWrites u k tid sig u₁ ∧
      O.signals.deliver u₁ k₁ tid O.signals.frameFailSig (userSide t) k' ∧ o = .resume t tid k' := by
  rcases d with ⟨-, k₁, u₁, hq, hw, d⟩ | ⟨hc, -⟩
  · rcases d with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, t, k', r, ro⟩
    · exact (hnk2 k₁ hq h).elim
    · exact (hfits k₁ u₁ hq hw h).elim
    · exact ⟨k₁, u₁, t, k', hq, hw, r, ro.2⟩
  · exact (hc ⟨hs, hnk, hf⟩).elim

/-- C4 (F11), positive: that forced handler entry is an outcome `Deliver` admits. -/
theorem deliver_frameFail_admits {u : UserSide} {k : O.K} {tid : O.Tid} {sig : Signal}
    {forced : Bool} {k₁ : O.K} {u₁ : UserSide} {t : State} {k' : O.K}
    (hs : sig ≠ O.signals.frameFailSig)
    (hnk : ¬ O.DefaultKills k tid sig forced) (hf : O.signals.frameFails u k tid sig)
    (hq : O.signals.dequeue k tid sig k₁) (hw : O.signals.frameFailWrites u k tid sig u₁)
    (hnk2 : ¬ O.DefaultKills k₁ tid O.signals.frameFailSig true)
    (hd : O.signals.deliver u₁ k₁ tid O.signals.frameFailSig (userSide t) k')
    (hi : O.resumeInv t k' tid) :
    O.Deliver u k tid sig forced (.resume t tid k') :=
  .one (Or.inl ⟨⟨hs, hnk, hf⟩, k₁, u₁, hq, hw, Or.inr (Or.inr ⟨hnk2, t, k', hd, hi, rfl⟩)⟩)

/-- F11: delivering `frameFailSig` itself is one attempt; a failed frame kills (`force_fatal_sig`). -/
theorem deliver_frameFailSig (u : UserSide) (k : O.K) (tid : O.Tid) (forced : Bool)
    (o : EventOutcome O.K O.Tid) :
    O.DeliverOne u k tid O.signals.frameFailSig forced o ↔
      O.DeliverCore u k tid O.signals.frameFailSig forced o := by
  constructor
  · rintro (⟨hc, -⟩ | ⟨-, d⟩)
    · exact (hc.1 rfl).elim
    · exact d
  · intro d; exact Or.inr ⟨fun hc => hc.1 rfl, d⟩

end OSWitness.Contract
end
