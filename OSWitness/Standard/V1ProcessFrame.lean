/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1ProcessFrameDefs
public import OSWitness.Deploy.Premise
import OSWitness.Linux.Faults
import OSWitness.Linux.LawsB5

/-! Thread and filter preservation for Linux events under a checked syscall policy.
A terminating event contributes no successor record. No quiet or single-thread
assumption is needed for the continuations, including a switch to a peer. -/
public section
namespace OSWitness.Standard.V1ProcessFrame
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {k l : LinuxK} {u : UserSide} {tid : Nat} {o : EventOutcome LinuxK Nat}

theorem Frame.refl (k : LinuxK) : Frame k k := ⟨rfl, rfl, rfl⟩

theorem Frame.trans {m : LinuxK} (h : Frame k l) (g : Frame l m) : Frame k m :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.trans h.2.2⟩

@[expose] def Continues (k : LinuxK) : EventOutcome LinuxK Nat → Prop
  | .resume _ _ l | .block l => Frame k l
  | .terminal _ => True

private theorem through (h : Frame k l) (g : Continues l o) : Continues k o := by
  cases o with
  | terminal => trivial
  | _ => exact h.trans g

private theorem signalOnly (h : SigOnly k l) : Frame k l := by
  obtain ⟨_, rfl⟩ := h
  exact Frame.refl k

private theorem delivery {sig : Signal} {forced : Bool}
    (h : (linuxOS vvar vdso fa).DeliverCore u k tid sig forced o) : Continues k o := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, t, l, hd, _, rfl⟩
  · trivial
  · trivial
  · change Frame k l
    apply signalOnly
    simp only [linuxOS, linuxSignals, deliverWith] at hd
    split at hd
    · exact hd.2.1
    · simp only [HandlerEntry] at hd
      repeat (first | exact hd.1 | exact hd | obtain ⟨_, hd⟩ := hd)

private theorem deliverOne {sig : Signal} {forced : Bool}
    (h : (linuxOS vvar vdso fa).DeliverOne u k tid sig forced o) : Continues k o := by
  rcases h with ⟨_, l, _, hq, _, hc⟩ | ⟨_, hc⟩
  · simp only [linuxOS, linuxSignals, dequeueWith] at hq
    exact through (signalOnly hq.1) (delivery hc)
  · exact delivery hc

private theorem deliver {sig : Signal} {forced : Bool}
    (h : (linuxOS vvar vdso fa).Deliver u k tid sig forced o) : Continues k o := by
  refine h.fold (R := fun _ k _ _ _ o => Continues k o) deliverOne ?_
  intro _ k _ _ _ _ k₁ _ _ h _ ih
  exact through (show Frame k k₁ from deliverOne h) ih

theorem returnAs_frame (h : (linuxOS vvar vdso fa).ReturnAs u k tid o) :
    Continues k o := by
  rcases h with ⟨_, t, _, _, rfl⟩ | ⟨_, _, hd⟩
  · exact Frame.refl k
  · exact deliver hd

private theorem switchFrom (h : (linuxOS vvar vdso fa).SwitchFrom u k tid o) :
    Continues k o := by
  rcases h with rfl | ⟨_, _, _, _, _, hr⟩
  · exact Frame.refl k
  · exact through (l := (linuxOS vvar vdso fa).threads.save k tid u.regs)
      (Frame.refl k) (returnAs_frame hr)

private theorem toUser (h : (linuxOS vvar vdso fa).ReturnToUser u k tid o) :
    Continues k o := by
  rcases h with h | h
  · exact returnAs_frame h
  · exact switchFrom h

private theorem silent {v : UserSide}
    (hs : (linuxOS vvar vdso fa).faults.silent u k tid v l)
    (hr : (linuxOS vvar vdso fa).ReturnToUser v l tid o) : Continues k o := by
  refine through ?_ (toUser hr)
  obtain ⟨_, ⟨_, _, hK⟩, _⟩ := hs
  rcases silentK_sig hK with rfl | ⟨_, rfl⟩ <;> exact Frame.refl k

private theorem fault {ent : Entry}
    (h : (linuxOS vvar vdso fa).FaultEvent ent u k tid o) : Continues k o := by
  obtain ⟨cls, _, h⟩ := h
  cases cls with
  | resolved =>
    obtain ⟨l, _, ⟨_, _, _, _, _, rfl⟩, _, _, _, hr⟩ := h
    refine through ?_ (toUser hr)
    exact Frame.refl k
  | emulated =>
    obtain ⟨_, _, hr⟩ := h
    exact toUser hr
  | unresolved => exact deliver h
  | silent =>
    obtain ⟨_, _, hs, hr⟩ := h
    exact silent hs hr

private theorem asyncEvent {ent : Entry}
    (h : (linuxOS vvar vdso fa).AsyncEvent ent u k tid o) : Continues k o := by
  obtain ⟨cls, _, h⟩ := h
  cases cls with
  | resolved | emulated => exact h.elim
  | unresolved => exact deliver h
  | silent =>
    obtain ⟨_, _, hs, hr⟩ := h
    exact silent hs hr

private theorem call {r : CallResult LinuxK}
    (keep : ∀ e v, r = .done e v → Frame k e.k')
    (h : (linuxOS vvar vdso fa).CallOutcome u k tid r o) : Continues k o := by
  cases r with
  | done e v =>
    obtain ⟨_, _, _, hr⟩ := h
    exact through (keep e v rfl) (toUser hr)
  | block key =>
    refine through ?_ (switchFrom h)
    exact Frame.refl k
  | restart =>
    rcases h with ⟨_, _, _, _, ⟨_, hr⟩ | ⟨_, _, hd⟩ | ⟨_, _, _, rfl⟩⟩
    · exact toUser hr
    · exact deliver hd
    · trivial
  | terminal =>
    subst o
    trivial

private theorem svc
    (allowed : (linuxOS vvar vdso fa).calls.seccomp k (callNr u) (callArgs u) = .allow ∨
      (linuxOS vvar vdso fa).calls.seccomp k (callNr u) (callArgs u) = .log → RowOK (callNr u))
    (h : (linuxOS vvar vdso fa).SvcEvent u k tid o) : Continues k o := by
  let O := linuxOS vvar vdso fa
  unfold OSContract.SvcEvent at h
  cases hd : (linuxOS vvar vdso fa).calls.seccomp k (callNr u) (callArgs u) <;>
    rw [hd] at h
  case killThread | killProcess | killBySignal =>
    subst o
    trivial
  case trap => exact deliver h
  case errno =>
    obtain ⟨_, _, _, _, hr⟩ := h
    exact toUser hr
  case allow | log =>
    have ok := allowed (by first | exact .inl hd | exact .inr hd)
    have hn : callNr u ≠ O.calls.nrSigreturn := ok.1
    simp only [O] at hn
    simp only [ite_eq_right hn] at h
    split at h
    · rename_i row he
      obtain ⟨r, hr, ho⟩ := h
      refine call ?_ ho
      intro e v eq
      subst r
      exact ok.2 row he _ e v hr
    · obtain ⟨_, _, _, _, hr⟩ := h
      exact toUser hr

/-- Faults, async entries and delivery preserve the frame independently of
the filter. Dispatch consults Policy only for allowed or logged syscalls. -/
theorem event_frame {p t : State} {filters : List (List Nat)}
    (pol : Policy fa filters) (hf : k.seccompFilters = filters) (hs : k.seccompStrict = false)
    (h : (linuxOS vvar vdso fa).Event p t k tid o) : Continues k o := by
  rcases h with ⟨_, _, rfl⟩ | h
  · trivial
  split at h
  · split at h
    · exact svc (pol k hf hs _ (Nat.mod_lt _ (by decide)) _) h
    · exact fault h
  · exact asyncEvent h

/-- An event keeps the frame, whatever filter is installed, if it is no system call, or a call whose row keeps the frame. No `Policy` is needed, so this also serves a process
without a filter: there `Policy` cannot hold, because `rt_sigreturn` is allowed. -/
theorem event_frame_row {p t : State} (row : SvcEntry p t → RowOK (callNr (userSide t)))
    (h : (linuxOS vvar vdso fa).Event p t k tid o) : Continues k o := by
  rcases h with ⟨_, _, rfl⟩ | h
  · trivial
  split at h
  · rename_i sync
    split at h
    · rename_i ec
      exact svc (fun _ => row ⟨sync, ec⟩) h
    · exact fault h
  · exact asyncEvent h

/-- An event that is no system call keeps the frame, whatever filter is installed. -/
theorem event_frame_noCall {p t : State} (none : ¬ SvcEntry p t)
    (h : (linuxOS vvar vdso fa).Event p t k tid o) : Continues k o :=
  event_frame_row (fun call => absurd call none) h

theorem env_frame {v : UserSide}
    (h : EnvStepSC (linuxOS vvar vdso fa) k tid u l v) : Frame k l := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨⟨_, _, rfl, _⟩, _⟩ |
      ⟨⟨_, _, rfl, _⟩, _⟩ | ⟨rfl, _⟩ | ⟨⟨_, _, _, _, _, _, rfl⟩, _⟩ <;> exact ⟨rfl, rfl, rfl⟩

end OSWitness.Standard.V1ProcessFrame
end
