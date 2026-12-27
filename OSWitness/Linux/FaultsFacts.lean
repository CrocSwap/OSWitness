/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Faults
public import OSWitness.Contract.Laws
/-!
# C3 for Linux: the laws `FaultsByRegion` and `SilentRseq`, and negatives
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable {emulates : Entry → Prop} {value : Entry → LinuxK → BitVec 64 → Prop}
  {rseqOf : LinuxK → Nat → Option RseqReg}

/-- Only a synchronous entry has an abort syndrome (D1602). -/
theorem faultAccess_sync {ent : Entry} {p : VA × AccessKind} (h : faultAccess ent = some p) :
    ent.kind = .sync := by
  by_cases hk : ent.kind = .sync
  · exact hk
  · simp [faultAccess, hk] at h

/-- C3-1 (A-F1): any contract whose space is `Linux.space` and whose faults are
`faultsWith` satisfies `FaultsByRegion`. -/
theorem faultsByRegion {O : OSContract} (hK : O.K = LinuxK) (hT : O.Tid = Nat)
    (hs : HEq O.space space) (hf : HEq O.faults (faultsWith emulates value rseqOf)) :
    O.FaultsByRegion := by
  obtain ⟨K, Tid, launch, resumeInv, sp, calls, faults, signals, provided, threads, exits⟩ := O
  simp only at hK hT hs hf
  subst hK hT
  cases hs; cases hf
  intro ent k tid va acc fa
  simp only [faultsWith, classifyWith, fa]
  by_cases hk : ent.kind = .sync
  · simp only [hk, ite_true]
    constructor
    · rintro (⟨al, _⟩ | ⟨_, h | ⟨_, _, h⟩⟩)
      · exact al
      · cases h
      · cases h
    · intro nal
      exact .inr ⟨nal, .inl rfl⟩
  · exact absurd (faultAccess_sync fa) hk

/-- A-F4: the silent step is the thread's rseq update. -/
theorem silentRseq {O : OSContract} (hK : O.K = LinuxK) (hT : O.Tid = Nat)
    (hf : HEq O.faults (faultsWith emulates value rseqOf))
    (hr : HEq O.threads.rseq rseqOf) : O.SilentRseq := by
  obtain ⟨K, Tid, launch, resumeInv, sp, calls, faults, signals, provided, threads, exits⟩ := O
  simp only at hK hT hf hr
  subst hK hT
  cases hf; cases hr
  intro u k tid u' k' h
  exact h.1

/-- A resolved fault keeps the region set. -/
theorem resolve_regions {ent : Entry} {k k' : LinuxK} {tid : Nat} (h : resolve ent k tid k') :
    k'.regions = k.regions := by
  obtain ⟨st, lz, sr, _, _, rfl⟩ := h
  rfl

/-! ## Negatives (non-vacuity) -/

/-- An abort the region set allows is never `SIGSEGV`, unless it is a tag-check fault or on a page into which
the stack would have to grow. -/
theorem allowed_not_segv {ent : Entry} {k : LinuxK} {tid : Nat} {va : VA} {acc : AccessKind}
    (fa : faultAccess ent = some (va, acc)) (al : space.Allows k va acc)
    (nt : tagCheckFault ent = false) (ns : ¬ k.stackReserve va) :
    ¬ classifyWith emulates ent k tid (.unresolved SIGSEGV) := by
  simp only [classifyWith, fa, faultAccess_sync fa, ite_true]
  rintro (⟨_, h | h | ⟨t, _⟩ | ⟨sr, _⟩⟩ | ⟨nal, _⟩)
  · cases h
  · cases h
  · rw [nt] at t; cases t
  · exact ns sr
  · exact nal al

/-- An unknown-instruction entry (EC 0) is only `SIGILL`: never resolved, emulated or silent. -/
theorem undef_only_sigill {ent : Entry} {k : LinuxK} {tid : Nat} {c : FaultClass}
    (sy : ent.kind = .sync) (ec : ent.ec = 0x00#6) (h : classifyWith emulates ent k tid c) :
    c = .unresolved SIGILL := by
  have fa : faultAccess ent = none := by simp [faultAccess, ec]
  simp only [classifyWith, sy, ite_true, fa, ec] at h
  simpa [accessTrapEC, ecSignal] using h

/-- A trapped `MRS` the kernel does not emulate is `SIGILL`, never emulated. -/
theorem mrs_not_emulated {ent : Entry} {k : LinuxK} {tid : Nat}
    (ec : ent.ec = 0x18#6) (ne : ¬ emulates ent) :
    ¬ classifyWith emulates ent k tid .emulated := by
  have fa : faultAccess ent = none := by simp [faultAccess, ec]
  by_cases hk : ent.kind = .sync
  · simp only [classifyWith, hk, fa, ec, ite_true]
    rintro (⟨e, _⟩ | ⟨_, h⟩)
    · exact ne e
    · cases h
  · simp only [classifyWith, hk, ite_false]
    intro h; cases h

/-- An interrupt is never a fault: an asynchronous entry is silent (its `ec`/`far` are stale). -/
theorem async_not_resolved {ent : Entry} {k : LinuxK} {tid : Nat} (hk : ent.kind ≠ .sync) :
    ¬ classifyWith emulates ent k tid .resolved := by
  simp only [classifyWith, hk, ite_false]
  intro h; cases h

end OSWitness.Linux
end
