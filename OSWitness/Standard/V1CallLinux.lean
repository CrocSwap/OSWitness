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
  kernel fields (burn-3: explicit);
- `F` avoids the lazy-free pages. For v1 the lazy-free set is empty after the seal: mimalloc's
  purge is off and `madvise` is not on the post-seal filter (runtime-arch, m14).

One hypothesis, `ResidencyRefined tid`, is the model refinement queued for Doug (one re-freeze of
`Linux/Faults.lean`, with `RseqCsCleared`; burn-3 and runtime-arch confirmed the finding). Its
clauses are exactly that refinement, so they become a theorem once the spine is re-frozen:
- a silent event keeps the content outside the rseq kernel fields, except that a lazy-free byte
  may read `0` (`silentWith`'s residency change is unconstrained in the spine; Linux reclaim and
  migration keep the bytes, and only an `MADV_FREE` page is discarded and faults back as zero:
  Deploy/Env's `LazyZero` shape);
- a silent event leaves `rseq_cs` unchanged or `0` (`RseqCsCleared`);
- silent events and resolved faults add no lazy-free page (only `madvise(MADV_FREE)` does).
It is a hypothesis of the theorem, not a premise; it is on the first card's OPEN list until Doug
decides. **The current model refutes it** (reviewer-3's plants `rev3_not_residencyRefined`, and
`rev3_not_silentRefined` for the earlier `SilentRefined`: a silent step may rewrite `stored` at a
non-resident, non-lazy-free byte), so `linuxQuietLaws` is vacuous until the
re-freeze, and no claim may cite it before then. `linuxQuiet_nonvacuous` gives a v1-shaped state
meeting `LinuxQuiet` (the quiet predicate is satisfiable; the hypothesis is not, yet).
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

private theorem sigBit_andNot11 (n : Nat) (hn : n ≠ 11) : sigBit n &&& ~~~sigBit 11 = sigBit n := by
  by_cases h : n ≤ 64
  · have all : ∀ m, m < 65 → m ≠ 11 → sigBit m &&& ~~~sigBit 11 = sigBit m := by decide
    exact all n (by omega) hn
  · simp [sigBit, show ¬ (1 ≤ n ∧ n ≤ 64) by omega]

/-- A silent event keeps `HandledBlocked`: on the `SIGSEGV` arm (`SilentSegv`), a handled SIGSEGV
was blocked, so its handler becomes `SIG_DFL`; every other signal keeps its handler and stays
blocked. -/
theorem handledBlocked_silent {reg : Option RseqReg} {k k1 k' : LinuxK} {tid : Nat}
    (hk1 : k1.sig = k.sig) (h : HandledBlocked k tid) (hK : SilentK reg k tid k1 k') :
    HandledBlocked k' tid := by
  have hs : k' = k1 ∨ SilentSegv k1 k' tid := by
    by_cases hw : RseqWritable reg k
    · exact hK.1 hw
    · exact .inr (hK.2 hw)
  rcases hs with e | hseg
  · rw [e]; intro n h1 h2; rw [hk1] at h1 h2 ⊢; exact h n h1 h2
  · obtain ⟨⟨ss, rfl, -, -, -, -, hbl, hact⟩, h11⟩ := hseg
    intro n h1 h2
    simp only [withSig] at h1 h2 h11 ⊢
    rw [hk1] at hbl hact h11
    by_cases hn : n = 11
    · subst hn
      rw [h11] at h1 h2
      split at h1
      · exact absurd rfl h1
      · rename_i hc
        rw [ite_eq_right_iff.mpr (fun x => absurd x hc)] at h2
        exact absurd (.inl (h 11 h1 h2).1) hc
    · rw [hact n hn] at h1 h2
      obtain ⟨hb, hd⟩ := h n h1 h2
      refine ⟨?_, hd⟩
      rcases hbl with e | e <;> rw [e]
      · exact hb
      · rw [BitVec.and_assoc, BitVec.and_comm (~~~sigBit 11), sigBit_andNot11 n hn]
        exact hb

/-- J4's quiet predicate for thread `tid` and footprint `F`. -/
structure LinuxQuiet (tid : Nat) (F : VA → Prop) (k : LinuxK) (u : UserSide) : Prop where
  handled : HandledBlocked k tid
  single : k.threads = [tid]
  rseq : ∀ a, k.rseqReg tid = some a →
    readLE (space.content k u) (a.1 + 8#64) 8 = some 0 ∧
      ∀ va, F va → ¬ InBuffers (linuxRseq a.1).kernelFields va
  /-- The `rseq_cs` field of the registered area lies in the low half (bit 55 clear), so a
  low-half read frame covers the quiet read (l6-prove, `linuxQuiet_of_memLow`). Real Linux:
  rseq() rejects an area failing `access_ok` (kernel/rseq.c:420), i.e. not below TASK_SIZE.
  Any arm64 VA_BITS ≤ 52 gives TASK_SIZE ≤ 2^52 and so bit 55 clear; GB10's 7.0.0-1019 kernel
  has CONFIG_ARM64_VA_BITS=48 (TASK_SIZE = 2^48). -/
  low : ∀ a, k.rseqReg tid = some a → ∀ i < 8, (a.1 + 8#64 + BitVec.ofNat 64 i).getLsbD 55 = false
  lazy : ∀ va, F va → ¬ k.lazyFree va

/-- The refinement of the silent event and the resolved fault queued for Doug: outside the rseq
kernel fields the content is kept or a lazy-free byte reads `0`; `rseq_cs` is unchanged or `0`;
no lazy-free page is added. -/
def ResidencyRefined (tid : Nat) : Prop :=
  (∀ u k u' k', (gb10Faults linuxRseqOf).silent u k tid u' k' →
    (∀ va, (∀ a, k.rseqReg tid = some a → ¬ InBuffers (linuxRseq a.1).kernelFields va) →
      space.content k' u' va = space.content k u va ∨
        (k.lazyFree va ∧ space.content k' u' va = some 0#8)) ∧
    (∀ a, k.rseqReg tid = some a →
      readLE (space.content k' u') (a.1 + 8#64) 8 = readLE (space.content k u) (a.1 + 8#64) 8 ∨
        readLE (space.content k' u') (a.1 + 8#64) 8 = some 0) ∧
    ∀ va, k'.lazyFree va → k.lazyFree va) ∧
  ∀ ent k k', (gb10Faults linuxRseqOf).resolve ent k tid k' → ∀ va, k'.lazyFree va → k.lazyFree va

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
theorem linuxQuietLaws (tid : Nat) (F : VA → Prop) (hS : ResidencyRefined tid) :
    QuietLaws (linuxOS vvar vdso fa) tid F (LinuxQuiet tid F) where
  deliver := by
    intro k u sig forced o hq hf h
    rcases linux_deliver hq.handled hf h with h | ⟨t, k', ho, hu, ⟨s', rfl⟩, ha, hb⟩
    · exact .inl h
    · refine .inr ⟨t, withSig k s', ho, ?_, ?_⟩
      · rw [hu]; exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
      · rw [hu]
        refine ⟨?_, hq.single, hq.rseq, hq.low, hq.lazy⟩
        intro n h1 h2
        simp only [withSig] at ha hb h1 h2 ⊢
        rw [ha] at h1 h2; rw [hb]
        exact hq.handled n h1 h2
  silent := by
    intro k u u' k' hq h
    have hS' := hS.1 u k u' k' h
    obtain ⟨hr, ⟨st, lz, hK⟩, _⟩ := h
    have hH := handledBlocked_silent (k1 := space.setResidency k st lz) rfl hq.handled hK
    rcases silentK_sig hK with rfl | ⟨s, rfl⟩
    all_goals
      refine ⟨⟨?_, fun _ => rfl, fun va hF => ?_⟩,
        hH, hq.single, fun a ha => ⟨?_, (hq.rseq a ha).2⟩, hq.low,
        fun va hF hl => hq.lazy va hF (hS'.2.2 va hl)⟩
      · change RseqUpdate (linuxRseqOf k tid) u u' at hr
        unfold linuxRseqOf at hr
        cases hreg : k.rseqReg tid with
        | none => rw [hreg] at hr; exact congrArg UserSide.regs hr
        | some a =>
          rw [hreg] at hr
          obtain ⟨_, _, _, hc⟩ := hr
          rw [critical_none_of_content (hq.rseq a hreg).1] at hc
          exact hc
      · rcases hS'.1 va (fun a ha => (hq.rseq a ha).2 va hF) with e | ⟨hl, _⟩
        · exact e
        · exact absurd hl (hq.lazy va hF)
      · rcases hS'.2.1 a ha with e | e
        · exact e.trans (hq.rseq a ha).1
        · exact e
  noPeer := by
    intro k u regs tid' hq hm
    change tid' ∈ k.threads at hm
    rw [hq.single] at hm
    exact List.mem_singleton.mp hm
  save := fun k u hq => ⟨hq.handled, hq.single, hq.rseq, hq.low, hq.lazy⟩
  resolve := by
    intro ent k u k' u' hq hr _ _ hc
    have hlz := hS.2 ent k k' hr
    obtain ⟨st, lz, sr, _, _, rfl⟩ := hr
    refine ⟨hq.handled, hq.single, fun a ha => ⟨?_, (hq.rseq a ha).2⟩, hq.low,
      fun va hF hl => hq.lazy va hF (hlz va hl)⟩
    have : space.content _ u' = space.content k u := funext hc
    rw [this]; exact (hq.rseq a ha).1

/-! ## Non-vacuity (D1772): a v1-shaped state is quiet -/

/-- The v1 dispositions: SIGBUS (7) and SIGSEGV (11) have a handler, every other signal is
`SIG_DFL` (runtime-arch m14: SigCgt = {7, 11}). -/
def v1Action (n : Nat) : Disposition :=
  if n = 7 ∨ n = 11 then ⟨0x1000#64, 0#64, 0#64, 0#64⟩ else ⟨0#64, 0#64, 0#64, 0#64⟩

/-- A v1-shaped kernel state: thread `tid` alone, every blockable signal blocked, the v1
dispositions, rseq registered at `area`, no lazy-free page. -/
def v1QuietK (tid : Nat) (area : VA) : LinuxK where
  fds := fun _ => none
  written := fun _ => []
  regions := fun _ => none
  stored := fun _ => none
  lazyFree := fun _ => False
  waiting := fun _ => none
  discards := fun _ => false
  tgid := tid
  rlimits := fun _ => (0, 0)
  dumpable := false
  noNewPrivs := true
  mlockedAll := true
  seccompFilters := []
  seccompStrict := false
  startBrk := 0
  brk := 0
  stackReserve := fun _ => False
  stdoutObj := 1
  stderrObj := 2
  threads := [tid]
  sig := ⟨v1Action, fun _ => ~~~unblockable, fun _ => 0#64, 0#64, fun _ => ⟨0#64, 0, 0#32⟩⟩
  auxv := []
  rseqReg := fun t => if t = tid then some (area, 32, 0#32) else none
  clearChildTid := fun _ => none
  robustList := fun _ => none
  pid := tid
  children := []
  saved := fun _ => none
  pacKeys := fun _ => pacKeysOf (default : State)
  taggedAddrCtrl := fun _ => 0#64
  owner := fun _ => none
  syncSet := fun _ => False
  declaredBy := fun _ => none

theorem readLE_zero : ∀ (p : VA) (n : Nat), readLE (fun _ => some 0#8) p n = some 0
  | _, 0 => rfl
  | p, n + 1 => by simp [readLE, readLE_zero _ n]

/-- **Non-vacuity of `LinuxQuiet`.** At the v1-shaped state, with zeroed user memory (so
`rseq_cs = 0`), `LinuxQuiet` holds for the footprint of every byte outside the rseq kernel
fields. -/
theorem linuxQuiet_nonvacuous (tid : Nat) (area : VA) (r : UserRegs) (m : VA → Option MapEntry)
    (harea : ∀ i < 8, (area + 8#64 + BitVec.ofNat 64 i).getLsbD 55 = false) :
    LinuxQuiet tid (fun va => ¬ InBuffers (linuxRseq area).kernelFields va) (v1QuietK tid area)
      ⟨r, m, fun _ => some 0#8⟩ where
  handled := by
    intro n h1 _
    simp only [v1QuietK, v1Action] at h1 ⊢
    by_cases hn : n = 7 ∨ n = 11
    · rcases hn with rfl | rfl <;> refine ⟨by decide, .inr (by simp [linuxDefault])⟩
    · simp [hn, sigDfl] at h1
  single := rfl
  rseq := by
    intro a ha
    simp only [v1QuietK, if_true, Option.some.injEq] at ha
    subst ha
    refine ⟨?_, fun _ h => h⟩
    have : space.content (v1QuietK tid area) ⟨r, m, fun _ => some 0#8⟩ = fun _ => some 0#8 := by
      funext va; simp [AddrSpaceSpec.content, space]
    rw [this]; exact readLE_zero _ 8
  low := by
    intro a ha
    simp only [v1QuietK, if_true, Option.some.injEq] at ha
    subst ha
    exact harea
  lazy := fun _ _ h => h

end OSWitness.Standard
end
