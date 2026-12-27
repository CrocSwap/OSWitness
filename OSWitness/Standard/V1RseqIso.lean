/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Faults
public import OSWitness.Standard.V1RseqIsoDefs
public import OSWitness.Linux.LawsB5
/-!
# Kernel events keep the rseq isolation fields (Doug 19:50Z, option (a): RseqCsIsolated)

The card's `RseqCsIsolated tid k` reads `k` only through `rseqReg`, `regions` (via `VvarByte`),
`syncSet` and `owner`. `IsoFields k k'` says a step keeps those four fields. For `linuxOS`:
- every kernel event whose entry is not an `SVC` (a fault, an emulated `MRS`, an interrupt, an
  external kill), and
- every return to a thread (`ReturnAs`, the wake arm of an own step)

ends, when it resumes or blocks, in a `K` with `IsoFields`. The steps involved are residency
changes (`setResidency`: `stored`, `lazyFree`, `stackReserve`), signal-state changes (`SigOnly`:
delivery, dequeue), and `save` (`saved`). A switch to a peer resumes the peer, not the thread. `SVC`
events (call rows, `rseq`, `mmap`, `futex`, ...) are not covered here: the card's window makes none.
Non-spine (a Standard witness file).
-/
@[expose] public section
namespace OSWitness.Standard.V1RseqIso
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

theorem isoFields_refl (k : LinuxK) : IsoFields k k := ⟨rfl, rfl, rfl, rfl⟩

theorem isoFields_trans {k k₁ k₂ : LinuxK} (h₁ : IsoFields k k₁) (h₂ : IsoFields k₁ k₂) :
    IsoFields k k₂ :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

theorem outIso_of {k k₁ : LinuxK} {o : EventOutcome LinuxK Nat} (h : IsoFields k k₁)
    (ho : OutIso k₁ o) : OutIso k o := by
  cases o with
  | resume _ _ k' => exact isoFields_trans h ho
  | block k' => exact isoFields_trans h ho
  | terminal _ => trivial

theorem isoFields_sigOnly {k k' : LinuxK} (h : SigOnly k k') : IsoFields k k' := by
  obtain ⟨s, rfl⟩ := h; exact isoFields_refl k

theorem isoFields_setResidency (k : LinuxK) (st : VA → Option (BitVec 8)) (lz : VA → Prop) :
    IsoFields k (space.setResidency k st lz) := isoFields_refl k

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}

theorem isoFields_save (k : LinuxK) (tid : Nat) (r : UserRegs) :
    IsoFields k ((linuxOS vvar vdso fa).threads.save k tid r) := isoFields_refl k

theorem isoFields_deliver {u : UserSide} {k : LinuxK} {tid : Nat} {sig : Signal} {u' : UserSide}
    {k' : LinuxK} (h : (linuxOS vvar vdso fa).signals.deliver u k tid sig u' k') :
    IsoFields k k' := by
  simp only [linuxOS, linuxSignals, deliverWith] at h
  have hs : SigOnly k k' := by
    split at h
    · exact h.2.1
    · simp only [HandlerEntry] at h
      repeat (first | exact h.1 | exact h | obtain ⟨_, h⟩ := h)
  exact isoFields_sigOnly hs

theorem isoFields_dequeue {k : LinuxK} {tid : Nat} {sig : Signal} {k' : LinuxK}
    (h : (linuxOS vvar vdso fa).signals.dequeue k tid sig k') : IsoFields k k' := by
  simp only [linuxOS, linuxSignals, dequeueWith] at h
  exact isoFields_sigOnly h.1

theorem isoFields_silent {u : UserSide} {k : LinuxK} {tid : Nat} {u' : UserSide} {k' : LinuxK}
    (h : (linuxOS vvar vdso fa).faults.silent u k tid u' k') : IsoFields k k' := by
  obtain ⟨_, ⟨st, lz, hK⟩, _⟩ := h
  rcases silentK_sig hK with rfl | ⟨s, rfl⟩ <;> exact isoFields_refl k

theorem isoFields_resolve {ent : Entry} {k : LinuxK} {tid : Nat} {k' : LinuxK}
    (h : (linuxOS vvar vdso fa).faults.resolve ent k tid k') : IsoFields k k' := by
  obtain ⟨st, lz, sr, _, _, rfl⟩ := h
  exact isoFields_refl k

theorem outIso_deliverCore {u : UserSide} {k : LinuxK} {tid : Nat} {sig : Signal} {forced : Bool}
    {o : EventOutcome LinuxK Nat} (h : (linuxOS vvar vdso fa).DeliverCore u k tid sig forced o) :
    OutIso k o := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, t, k', hd, _, rfl⟩
  · trivial
  · trivial
  · exact isoFields_deliver hd

theorem outIso_deliverOne {u : UserSide} {k : LinuxK} {tid : Nat} {sig : Signal} {forced : Bool}
    {o : EventOutcome LinuxK Nat} (h : (linuxOS vvar vdso fa).DeliverOne u k tid sig forced o) :
    OutIso k o := by
  rcases h with ⟨_, k₁, _, hq, _, hc⟩ | ⟨_, hc⟩
  · exact outIso_of (isoFields_dequeue hq) (outIso_deliverCore hc)
  · exact outIso_deliverCore hc

theorem outIso_deliver {u : UserSide} {k : LinuxK} {tid : Nat} {sig : Signal} {forced : Bool}
    {o : EventOutcome LinuxK Nat} (h : (linuxOS vvar vdso fa).Deliver u k tid sig forced o) :
    OutIso k o := by
  refine h.fold (R := fun _ k _ _ _ o => OutIso k o) outIso_deliverOne ?_
  intro _ k _ _ _ _ k₁ _ _ h _ ih
  exact outIso_of (show IsoFields k k₁ from outIso_deliverOne h) ih

/-- **The wake arm**: a return to a thread keeps the fields. -/
theorem outIso_returnAs {u : UserSide} {k : LinuxK} {tid : Nat} {o : EventOutcome LinuxK Nat}
    (h : (linuxOS vvar vdso fa).ReturnAs u k tid o) : OutIso k o := by
  rcases h with ⟨_, t, _, _, rfl⟩ | ⟨sig, _, hd⟩
  · exact isoFields_refl k
  · exact outIso_deliver hd

theorem outIso_switchFrom {u : UserSide} {k : LinuxK} {tid : Nat} {o : EventOutcome LinuxK Nat}
    (h : (linuxOS vvar vdso fa).SwitchFrom u k tid o) : OutIso k o := by
  rcases h with rfl | ⟨tid', r, _, _, _, hr⟩
  · exact isoFields_save k tid u.regs
  · exact outIso_of (isoFields_save k tid u.regs) (outIso_returnAs hr)

theorem outIso_returnToUser {u : UserSide} {k : LinuxK} {tid : Nat} {o : EventOutcome LinuxK Nat}
    (h : (linuxOS vvar vdso fa).ReturnToUser u k tid o) : OutIso k o := by
  rcases h with h | h
  · exact outIso_returnAs h
  · exact outIso_switchFrom h

theorem outIso_faultEvent {ent : Entry} {u : UserSide} {k : LinuxK} {tid : Nat}
    {o : EventOutcome LinuxK Nat} (h : (linuxOS vvar vdso fa).FaultEvent ent u k tid o) :
    OutIso k o := by
  obtain ⟨cls, _, h⟩ := h
  cases cls with
  | resolved =>
    obtain ⟨k', u', hr, _, _, _, hu⟩ := h
    exact outIso_of (isoFields_resolve hr) (outIso_returnToUser hu)
  | emulated =>
    obtain ⟨v, _, hu⟩ := h
    exact outIso_returnToUser hu
  | unresolved sig => exact outIso_deliver h
  | silent =>
    obtain ⟨u', k', hs, hu⟩ := h
    exact outIso_of (isoFields_silent hs) (outIso_returnToUser hu)

theorem outIso_asyncEvent {ent : Entry} {u : UserSide} {k : LinuxK} {tid : Nat}
    {o : EventOutcome LinuxK Nat} (h : (linuxOS vvar vdso fa).AsyncEvent ent u k tid o) :
    OutIso k o := by
  obtain ⟨cls, _, h⟩ := h
  cases cls with
  | resolved => exact h.elim
  | emulated => exact h.elim
  | unresolved sig => exact outIso_deliver h
  | silent =>
    obtain ⟨u', k', hs, hu⟩ := h
    exact outIso_of (isoFields_silent hs) (outIso_returnToUser hu)

/-- **A kernel event whose entry is not an `SVC` keeps the fields** (resume or block outcome). -/
theorem outIso_event {p t : State} {k : LinuxK} {tid : Nat} {o : EventOutcome LinuxK Nat}
    (hns : (entryOf p t).kind = .sync → (entryOf p t).ec ≠ 0x15#6)
    (h : (linuxOS vvar vdso fa).Event p t k tid o) : OutIso k o := by
  rcases h with ⟨sig, _, rfl⟩ | h
  · trivial
  · by_cases hk : (entryOf p t).kind = .sync
    · rw [if_pos hk, if_neg (hns hk)] at h
      exact outIso_faultEvent h
    · rw [if_neg hk] at h
      exact outIso_asyncEvent h

/-- The resume arm of an own step (non-`SVC` entry). -/
theorem linuxOS_event_resume_iso {p t s' : State} {k k' : LinuxK} {tid tid' : Nat}
    (hns : (entryOf p t).kind = .sync → (entryOf p t).ec ≠ 0x15#6)
    (h : (linuxOS vvar vdso fa).Event p t k tid (.resume s' tid' k')) : IsoFields k k' :=
  outIso_event hns h

/-- The block arm of an own step (non-`SVC` entry). -/
theorem linuxOS_event_block_iso {p t : State} {k k' : LinuxK} {tid : Nat}
    (hns : (entryOf p t).kind = .sync → (entryOf p t).ec ≠ 0x15#6)
    (h : (linuxOS vvar vdso fa).Event p t k tid (.block k')) : IsoFields k k' :=
  outIso_event hns h

/-- The wake arm of an own step. -/
theorem linuxOS_returnAs_resume_iso {u : UserSide} {k k' : LinuxK} {tid tid' : Nat} {s' : State}
    (h : (linuxOS vvar vdso fa).ReturnAs u k tid (.resume s' tid' k')) : IsoFields k k' :=
  outIso_returnAs h

end OSWitness.Standard.V1RseqIso
end
