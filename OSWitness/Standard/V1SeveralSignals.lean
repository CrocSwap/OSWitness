/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.OSDefs
/-!
# Several signals in one return to the program, and a signal from outside

Linux delivers signals until none is left before the program runs again (kernel/entry/common.c:41-82). The example
has two signals, both ignored: SIGCHLD (17) and SIGURG (23). After one return both are gone. `Deliver` allows this,
`DeliverOne` doesn't: it takes only the first one.
-/
@[expose] public section
namespace OSWitness.Standard.SeveralSignals
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}

/-- `k` with other waiting signals for the thread `tid`. -/
private def waits (k : LinuxK) (tid : Nat) (w : BitVec 64) : LinuxK :=
  withSig k { k.sig with pending := fun t => if t = tid then w else k.sig.pending t }

private theorem drop {t : State} {k : LinuxK} {tid n : Nat} {w w' : BitVec 64} (hi : linuxResumeInv t k tid)
    (ign : (k.sig.action n).handler = sigIgn) (hw : w &&& sigBit n ≠ 0#64) (hw' : w' = w &&& ~~~sigBit n) :
    (linuxOS vvar vdso fa).DeliverOne (userSide t) (waits k tid w) tid ⟨n⟩ false
      (.resume t tid (waits k tid w')) := by
  have nk : ¬ (linuxOS vvar vdso fa).DefaultKills (waits k tid w) tid ⟨n⟩ false := by
    rintro ⟨h | ⟨h, -⟩, -⟩
    · exact absurd (ign.symm.trans h) (by decide)
    · cases h
  refine .inr ⟨fun h => h.2.2.2.1 ign, .inr (.inr ⟨nk, t, waits k tid w', ?_, hi, rfl⟩)⟩
  change (if (k.sig.action n).handler = sigDfl ∨ (k.sig.action n).handler = sigIgn then _ else _)
  rw [ite_eq_left (Or.inr ign)]
  refine ⟨rfl, ⟨_, rfl⟩, ⟨?_, fun s hs => ?_⟩, rfl, rfl, rfl⟩
  · simp [waits, withSig, hw, hw']
  · simp [waits, withSig, hs]

/-- Two ignored signals wait. After one return both are gone, which one delivery alone doesn't allow. -/
theorem two_ignored {t : State} {k : LinuxK} {tid : Nat} (hi : linuxResumeInv t k tid)
    (ign : ∀ n, (k.sig.action n).handler = sigIgn) (open_ : k.sig.blocked tid = 0#64)
    (hp : k.sig.pending tid = sigBit 17 ||| sigBit 23) :
    ∃ k₂ : LinuxK, k₂.sig.pending tid = 0#64 ∧
      (linuxOS vvar vdso fa).Deliver (userSide t) k tid ⟨17⟩ false (.resume t tid k₂) ∧
      ¬ (linuxOS vvar vdso fa).DeliverOne (userSide t) k tid ⟨17⟩ false (.resume t tid k₂) := by
  have hk : k = waits k tid (sigBit 17 ||| sigBit 23) := by
    have : (fun s => if s = tid then sigBit 17 ||| sigBit 23 else k.sig.pending s) = k.sig.pending := by
      funext s; split
      · rename_i h; rw [h, hp]
      · rfl
    simp [waits, withSig, this]
  have one := drop (vvar := vvar) (vdso := vdso) (fa := fa) (w := sigBit 17 ||| sigBit 23) (w' := sigBit 23) hi
    (ign 17) (by decide) (by decide)
  have two := drop (vvar := vvar) (vdso := vdso) (fa := fa) (w := sigBit 23) (w' := 0#64) hi (ign 23)
    (by decide) (by decide)
  refine ⟨waits k tid 0#64, by simp [waits, withSig], ?_, ?_⟩
  · rw [← hk] at one
    refine .more one ⟨?_, ?_⟩ (.one two)
    · show ((if tid = tid then sigBit 23 else _) ||| _) &&& sigBit 23 ≠ 0#64
      rw [ite_eq_left rfl]
      intro h
      have := congrArg (·.getLsbD 22) h
      simp [sigBit] at this
    · show ¬ (k.sig.blocked tid &&& sigBit 23 ≠ 0#64)
      rw [open_]; decide
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact h.2.2.2.1 (ign 17)
    · rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, t', l, hd, -, h⟩
      · cases h
      · cases h
      · cases h
        change deliverWith vdso _ _ _ _ _ _ at hd
        unfold deliverWith at hd
        simp only at hd
        rw [ite_eq_left (Or.inr (ign 17))] at hd
        obtain ⟨-, -, ⟨hq, -⟩, -⟩ := hd
        simp only [hp] at hq
        rw [ite_eq_left (by decide)] at hq
        rcases hq.1 with h | ⟨h, -⟩
        · have h0 : (waits k tid 0#64).sig.pending tid = 0#64 := by simp [waits, withSig]
          exact absurd (h0.symm.trans h) (by decide)
        · exact absurd h (by decide)

/-- A SIGTERM (15) from outside can arrive at any time. If the thread doesn't block it, it can then be delivered. -/
theorem sigterm_arrives {k : LinuxK} {tid : Nat} (open_ : k.sig.blocked tid = 0#64) :
    ∃ k', (linuxOS vvar vdso fa).signals.arrive k k' ∧ (linuxOS vvar vdso fa).Deliverable k' tid ⟨15⟩ := by
  refine ⟨_, ⟨15, none, true, by decide, by decide, by decide, rfl⟩, ?_, ?_⟩
  · intro h
    have := congrArg (·.getLsbD 14) h
    simp [withSig, sigBit] at this
  · show ¬ (k.sig.blocked tid &&& sigBit 15 ≠ 0#64)
    rw [open_]; decide

/-- If moreover the program has no handler for it, that SIGTERM can end the process at the next entry into Linux. -/
theorem sigterm_fatal {k : LinuxK} {tid : Nat} (mem : tid ∈ k.threads) (open_ : k.sig.blocked tid = 0#64)
    (dfl : (k.sig.action 15).handler = 0#64) :
    ∃ k', (linuxOS vvar vdso fa).signals.arrive k k' ∧ FatalPending k' 15 := by
  refine ⟨_, ⟨15, none, true, by decide, by decide, by decide, rfl⟩, by decide, by decide, rfl, dfl, tid, mem, ?_, ?_⟩
  · show k.sig.blocked tid &&& sigBit 15 = 0#64
    rw [open_]; decide
  · intro h
    have := congrArg (·.getLsbD 14) h
    simp [withSig, sigBit] at this

end OSWitness.Standard.SeveralSignals
end
