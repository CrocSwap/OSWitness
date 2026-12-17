/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CallLinuxA
public import OSWitness.Standard.V1CallLinuxR
/-!
# Linux admits an interrupt resume into a chosen state (TrustV witness, piece c1)

burn-3 17:28Z (TrustV non-vacuity, resume arm): the contract's kernel `Event` for an asynchronous
entry admits `.resume s` for a target `s` that the card's system-side facts can hold at, so the
trusted clause is consistent with the contract's resume constraints. Stated over `Event` directly,
with no Sail cycle (burn-3: no `EntryStep` witness is needed for this lemma).

At `linuxOS` (and `linuxOSR`), an IRQ/FIQ/SError entry is classified `.silent`. The silent transition
that changes nothing is admitted when the thread has no rseq registration. With no deliverable
signal, `ReturnAs` resumes at any state with the entry's user side that satisfies the resume
invariant. So `Event p t k tid (.resume s tid k)` holds whenever `userSide t = userSide s`, `s`
satisfies `resumeInv s k tid`, the entry is asynchronous, and `k` has no rseq registration and no
deliverable signal for `tid`.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ResumeView
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-- An asynchronous entry is classified `.silent` at GB10 Linux. -/
theorem gb10_classify_async {ent : Entry} {k : LinuxK} {tid : Nat} (h : ent.kind ≠ .sync) :
    (gb10Faults linuxRseqOf).classify ent k tid .silent := by
  simp only [gb10Faults, faultsEmul, faultsWith, classifyWith, h, ↓reduceIte]

/-- With no rseq registration, the silent transition that keeps the user side and kernel state is
admitted (the spine's `silentWith`). -/
theorem gb10_silent_refl {u : UserSide} {k : LinuxK} {tid : Nat} (hr : k.rseqReg tid = none) :
    (gb10Faults linuxRseqOf).silent u k tid u k := by
  refine ⟨?_, ⟨k.stored, k.lazyFree,
    silentK_of_writable _ (by simp [linuxRseqOf, hr, RseqWritable])
      (by simp [linuxRseqOf, hr, RseqRedirect])⟩, fun _ _ => Or.inl rfl, ?_,
    fun _ h => h⟩
  · change RseqUpdate (linuxRseqOf k tid) u u
    simp [linuxRseqOf, hr, RseqUpdate]
  · intro a ha; rw [hr] at ha; cases ha

/-- The same at the restricted family (`SilentClause` holds for the identity). -/
theorem gb10R_silent_refl {u : UserSide} {k : LinuxK} {tid : Nat} (hr : k.rseqReg tid = none) :
    gb10FaultsR.silent u k tid u k :=
  ⟨gb10_silent_refl hr, fun _ _ => Or.inl rfl,
    ⟨fun a ha => by simp [hr] at ha, fun _ h => h⟩⟩

/-- **c1 at `linuxOS`.** Linux admits the asynchronous-entry event `p → t` resuming at `s`. -/
theorem linuxOS_async_resume {p t s : State} {k : LinuxK} {tid : Nat}
    (hasync : (entryOf p t).kind ≠ .sync) (hu : userSide t = userSide s)
    (hr : k.rseqReg tid = none) (hsig : ∀ sig, ¬ (linuxOS vvar vdso fa).Deliverable k tid sig)
    (hinv : (linuxOS vvar vdso fa).resumeInv s k tid) :
    (linuxOS vvar vdso fa).Event p t k tid (.resume s tid k) := by
  refine .inr ?_
  rw [if_neg hasync]
  exact ⟨.silent, gb10_classify_async hasync, userSide t, k, gb10_silent_refl hr,
    .inl (.inl ⟨hsig, s, hu.symm, hinv, rfl⟩)⟩

/-- **c1 at `linuxOSR`** (the restricted contract, option B). -/
theorem linuxOSR_async_resume {p t s : State} {k : LinuxK} {tid : Nat}
    (hasync : (entryOf p t).kind ≠ .sync) (hu : userSide t = userSide s)
    (hr : k.rseqReg tid = none) (hsig : ∀ sig, ¬ (linuxOSR vvar vdso fa).Deliverable k tid sig)
    (hinv : (linuxOSR vvar vdso fa).resumeInv s k tid) :
    (linuxOSR vvar vdso fa).Event p t k tid (.resume s tid k) := by
  refine .inr ?_
  rw [if_neg hasync]
  exact ⟨.silent, gb10_classify_async (k := k) (tid := tid) hasync, userSide t, k, gb10R_silent_refl hr,
    .inl (.inl ⟨hsig, s, hu.symm, hinv, rfl⟩)⟩

/-- An IRQ entry (the entry state's PC in the IRQ vector slot, `entryKindOf`) is asynchronous. -/
theorem async_of_irq_pc {p t : State} (h : t.regs._PC.extractLsb' 7 2 = 1#2) :
    (entryOf p t).kind ≠ .sync := by
  rw [entryOf_kind_irq h]; decide

end OSWitness.Standard.V1ResumeView
end
