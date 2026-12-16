/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1Call
public import OSWitness.Linux.OS
public import OSWitness.Linux.V1Rseq
/-!
# J4: the Linux v1 instance of `QuietLaws` (Phase C M1b'; D1746, D1759)

`linuxQuietLaws`: for the GB10 Linux contract, thread `tid` and a footprint `F`, the predicate
`LinuxQuiet tid F` meets `QuietLaws`. `LinuxQuiet` says:
- every signal with a handler is blocked and kills by default (`HandledBlocked`). For the v1 signer
  the handled signals are SIGSEGV and SIGBUS (runtime-arch m14/gdb: SigCgt = {7, 11}), both
  blocked by `AllBlockableBlocked` (D1759) and core by default. A forced blocked signal takes its
  default (spine `DefaultApplies`, Linux `force_sig_info_to_task`), so no handler runs;
- `tid` is the only thread;
- if rseq is registered, `rseq_cs` reads `0` in the thread's content, and `F` avoids the rseq
  kernel fields (burn-3: explicit).

One hypothesis, `SilentRefined tid`, is the model refinement queued for Doug (with `RseqCsCleared`,
runtime-arch's source list): a silent event keeps the content outside the rseq kernel fields
(`silentWith`'s residency change is unconstrained in the spine-locked `Linux/Faults.lean`, while
Linux reclaim and migration keep the bytes; v1 has no lazy-free pages after the seal), and leaves
`rseq_cs` unchanged or `0`. It is a hypothesis of the theorem, not a premise, and it is on the first
card's OPEN list until Doug decides.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-- Every signal with a handler (neither `SIG_DFL` nor `SIG_IGN`) is blocked for `tid` and
terminates or dumps core by default. -/
def HandledBlocked (k : LinuxK) (tid : Nat) : Prop :=
  ∀ n, (k.sig.action n).handler ≠ sigDfl → (k.sig.action n).handler ≠ sigIgn →
    k.sig.blocked tid &&& sigBit n ≠ 0#64 ∧
      (linuxDefault ⟨n⟩ = .terminate ∨ linuxDefault ⟨n⟩ = .core)

/-- J4's quiet predicate for thread `tid` and footprint `F`. -/
structure LinuxQuiet (tid : Nat) (F : VA → Prop) (k : LinuxK) (u : UserSide) : Prop where
  handled : HandledBlocked k tid
  single : k.threads = [tid]
  rseq : ∀ a, k.rseqReg tid = some a →
    readLE (space.content k u) (a.1 + 8#64) 8 = some 0 ∧
      ∀ va, F va → ¬ InBuffers (linuxRseq a.1).kernelFields va

/-- The refinement of the silent event queued for Doug: content outside the rseq kernel fields is
kept, and `rseq_cs` is unchanged or `0`. -/
def SilentRefined (tid : Nat) : Prop :=
  ∀ u k u' k', (gb10Faults linuxRseqOf).silent u k tid u' k' →
    (∀ va, (∀ a, k.rseqReg tid = some a → ¬ InBuffers (linuxRseq a.1).kernelFields va) →
      space.content k' u' va = space.content k u va) ∧
    (∀ a, k.rseqReg tid = some a →
      readLE (space.content k' u') (a.1 + 8#64) 8 = readLE (space.content k u) (a.1 + 8#64) 8 ∨
        readLE (space.content k' u') (a.1 + 8#64) 8 = some 0)

/-- Bytes a memory has are the bytes the content has. -/
theorem readLE_mono {m m' : VA → Option (BitVec 8)} (h : ∀ va b, m va = some b → m' va = some b) :
    ∀ (va : VA) (n : Nat) (v : Nat), readLE m va n = some v → readLE m' va n = some v
  | _, 0, _, hv => hv
  | va, n + 1, v, hv => by
    simp only [readLE, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨b, hb, rest, hr, hv⟩ := hv
    exact ⟨b, h va b hb, rest, readLE_mono h _ n rest hr, hv⟩

theorem mem_content {k : LinuxK} {u : UserSide} {va : VA} {b : BitVec 8} (h : u.mem va = some b) :
    space.content k u va = some b := by
  simp [AddrSpaceSpec.content, h]

/-- With `rseq_cs = 0` in the content, the region names no critical section. -/
theorem critical_none_of_content {k : LinuxK} {u : UserSide} {area : VA}
    (h : readLE (space.content k u) (area + 8#64) 8 = some 0) :
    (linuxRseq area).critical u.mem = none := by
  cases hm : readLE u.mem (area + 8#64) 8 with
  | none => simp [linuxRseq, hm]
  | some c =>
    have := readLE_mono (fun va b hb => mem_content (k := k) hb) _ 8 c hm
    rw [h] at this
    cases this
    exact linuxRseq_critical_none area u.mem hm

variable {vvar vdso fa}

theorem linux_handled_kills {k : LinuxK} {tid : Nat} {sig : Signal} {forced : Bool}
    (hh : HandledBlocked k tid)
    (hf : forced = true ∨ (linuxOS vvar vdso fa).Deliverable k tid sig)
    (h1 : (k.sig.action sig.num).handler ≠ sigDfl) (h2 : (k.sig.action sig.num).handler ≠ sigIgn) :
    (linuxOS vvar vdso fa).DefaultKills k tid sig forced := by
  obtain ⟨hb, hd⟩ := hh sig.num h1 h2
  rcases hf with hf | hf
  · refine ⟨.inr ⟨hf, .inl hb⟩, ?_⟩
    cases sig; exact hd
  · exact absurd hb hf.2

/-- One delivery attempt of a quiet thread: a termination, or no handler runs (Linux `NoHandler`:
user side unchanged, signal state only, same actions and mask). -/
theorem linux_deliverCore {k : LinuxK} {tid : Nat} {u : UserSide} {sig : Signal} {forced : Bool}
    {o : EventOutcome LinuxK Nat}
    (hk : (k.sig.action sig.num).handler ≠ sigDfl → (k.sig.action sig.num).handler ≠ sigIgn →
      (linuxOS vvar vdso fa).DefaultKills k tid sig forced)
    (h : (linuxOS vvar vdso fa).DeliverCore u k tid sig forced o) :
    (∃ e, o = .terminal e) ∨
      ∃ t k', o = .resume t tid k' ∧ userSide t = u ∧ SigOnly k k' ∧
        k'.sig.action = k.sig.action ∧ k'.sig.blocked = k.sig.blocked := by
  rcases h with ⟨_, ho⟩ | ⟨_, _, ho⟩ | ⟨hnk, t, k', hd, _, ho⟩
  · exact .inl ⟨_, ho⟩
  · exact .inl ⟨_, ho⟩
  · change deliverWith vdso u k tid sig (userSide t) k' at hd
    unfold deliverWith at hd
    dsimp only at hd
    by_cases hn : (k.sig.action sig.num).handler = sigDfl ∨ (k.sig.action sig.num).handler = sigIgn
    · rw [if_pos hn] at hd
      obtain ⟨hu, hs, _, ha, hb, _⟩ := hd
      exact .inr ⟨t, k', ho, hu, hs, ha, hb⟩
    · exact absurd (hk (fun e => hn (.inl e)) (fun e => hn (.inr e))) hnk

theorem linux_deliver {k : LinuxK} {tid : Nat} {u : UserSide} {sig : Signal} {forced : Bool}
    {o : EventOutcome LinuxK Nat} (hh : HandledBlocked k tid)
    (hf : forced = true ∨ (linuxOS vvar vdso fa).Deliverable k tid sig)
    (h : (linuxOS vvar vdso fa).Deliver u k tid sig forced o) :
    (∃ e, o = .terminal e) ∨
      ∃ t k', o = .resume t tid k' ∧ userSide t = u ∧ SigOnly k k' ∧
        k'.sig.action = k.sig.action ∧ k'.sig.blocked = k.sig.blocked := by
  have hk := fun h1 h2 => linux_handled_kills (vvar := vvar) (vdso := vdso) (fa := fa) hh hf h1 h2
  rcases h with ⟨⟨_, hnk, hff⟩, _⟩ | ⟨_, h⟩
  · change frameFailsWith u k tid sig at hff
    dsimp only [frameFailsWith] at hff
    exact absurd (hk hff.1 hff.2.1) hnk
  · exact linux_deliverCore hk h

/-- **J4.** The Linux v1 instance of `QuietLaws`. -/
theorem linuxQuietLaws (tid : Nat) (F : VA → Prop) (hS : SilentRefined tid) :
    QuietLaws (linuxOS vvar vdso fa) tid F (LinuxQuiet tid F) where
  deliver := by
    intro k u sig forced o hq hf h
    rcases linux_deliver hq.handled hf h with h | ⟨t, k', ho, hu, ⟨s', rfl⟩, ha, hb⟩
    · exact .inl h
    · refine .inr ⟨t, withSig k s', ho, ?_, ?_⟩
      · rw [hu]; exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
      · rw [hu]
        refine ⟨?_, hq.single, hq.rseq⟩
        intro n h1 h2
        simp only [withSig] at ha hb h1 h2 ⊢
        rw [ha] at h1 h2; rw [hb]
        exact hq.handled n h1 h2
  silent := by
    intro k u u' k' hq h
    have hS' := hS u k u' k' h
    obtain ⟨hr, st, lz, rfl⟩ := h
    refine ⟨⟨?_, fun _ => rfl, fun va hF => hS'.1 va fun a ha => (hq.rseq a ha).2 va hF⟩,
      hq.handled, hq.single, fun a ha => ⟨?_, (hq.rseq a ha).2⟩⟩
    · change RseqUpdate (linuxRseqOf k tid) u u' at hr
      unfold linuxRseqOf at hr
      cases hreg : k.rseqReg tid with
      | none => rw [hreg] at hr; exact congrArg UserSide.regs hr
      | some a =>
        rw [hreg] at hr
        obtain ⟨_, _, hc⟩ := hr
        rw [critical_none_of_content (hq.rseq a hreg).1] at hc
        exact hc
    · rcases hS'.2 a ha with e | e
      · exact e.trans (hq.rseq a ha).1
      · exact e
  noPeer := by
    intro k u regs tid' hq hm
    change tid' ∈ k.threads at hm
    rw [hq.single] at hm
    exact List.mem_singleton.mp hm
  save := fun k u hq => ⟨hq.handled, hq.single, hq.rseq⟩
  resolve := by
    intro ent k u k' u' hq hr _ _ hc
    obtain ⟨st, lz, sr, _, rfl⟩ := hr
    refine ⟨hq.handled, hq.single, fun a ha => ⟨?_, (hq.rseq a ha).2⟩⟩
    have : space.content _ u' = space.content k u := funext hc
    rw [this]; exact (hq.rseq a ha).1

end OSWitness.Standard
end
