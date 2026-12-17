/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.LawsC4Facts
/-!
# Witnesses for both arms of `silentWith` (Doug D2276)

A silent event stores to the thread's rseq kernel fields with `put_user`. `linuxOS_silent_rseq_ok`:
the `struct rseq` at 0 lies in a writable region, and the event keeps the kernel state (the
residency change of the identity). `linuxOS_silent_rseq_segv`: no region maps it, so the store fails
and the event forces `SIGSEGV`: the kernel state gains SIGSEGV pending for the thread. Both start
from a launch state with a registration at 0, all user memory unreadable (so no critical section is
named and the registers are kept), SIGSEGV blocked and nothing pending.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-- The launch kernel state with a `struct rseq` registered at 0 for every thread, region set
`rg`, SIGSEGV blocked, nothing pending and no lazy-free byte. -/
private def kRseq (k0 : LinuxK) (rg : VA → Option Region) : LinuxK :=
  { k0 with
    regions := rg
    lazyFree := fun _ => False
    rseqReg := fun _ => some (0#64, 32, 0#32)
    sig := { k0.sig with blocked := fun _ => sigBit 11, pending := fun _ => 0#64 } }

/-- The user side with no readable byte. -/
private def uNone (u : UserSide) : UserSide := { u with mem := fun _ => none }

private theorem crit_none : (linuxRseq 0#64).critical (fun _ => none) = none := by decide

/-- A silent event that keeps the user side is an rseq update when no byte is readable. -/
private theorem upd_refl (u : UserSide) :
    RseqUpdate (some (linuxRseq 0#64)) (uNone u) (uNone u) := by
  refine ⟨fun _ _ => rfl, rfl, fun _ _ => .inl fun _ _ => rfl, ?_⟩
  show (match (linuxRseq 0#64).critical (fun _ => none) with
    | some (start, len, abort) =>
        if start ≤ (uNone u).regs.pc.toNat ∧ (uNone u).regs.pc.toNat < start + len then
          (uNone u).regs = { (uNone u).regs with pc := BitVec.ofNat 64 abort } ∨
            (uNone u).regs = (uNone u).regs
        else (uNone u).regs = (uNone u).regs
    | none => (uNone u).regs = (uNone u).regs)
  rw [crit_none]

/-- **Writable arm.** A registered `struct rseq` in a writable region: the silent event is
admitted with the kernel state kept, and its premise `RseqWritable` holds. -/
theorem linuxOS_silent_rseq_ok : ∃ u k tid,
    (linuxOS vvar vdso fa).faults.silent u k tid u k ∧ k.rseqReg tid ≠ none ∧
    RseqWritable (linuxRseqOf k tid) k := by
  obtain ⟨s, k0, tid, -⟩ := B5Witness.linuxLaunch_init_admits
  let k := kRseq k0 (fun _ => some ⟨protPerms 3#64, .anon⟩)
  have hw : RseqWritable (linuxRseqOf k tid) k :=
    rseqWritable_linux _ _ fun _ _ => ⟨_, rfl, by decide⟩
  exact ⟨uNone (userSide s), k, tid,
    ⟨upd_refl _, ⟨k.stored, k.lazyFree,
      silentK_of_writable _ hw (rseqRedirect_of_critical _ crit_none)⟩, fun _ _ => .inl rfl,
      fun _ _ => .inl rfl, fun _ h => h⟩, by simp [k, kRseq], hw⟩

/-- **SIGSEGV arm.** A registered `struct rseq` that no region maps: the silent event is admitted,
its premise `¬ RseqWritable` holds, and it leaves SIGSEGV pending for the thread
(`force_sig(SIGSEGV)`), which was not pending before. -/
theorem linuxOS_silent_rseq_segv : ∃ u k tid k',
    (linuxOS vvar vdso fa).faults.silent u k tid u k' ∧
    ¬ RseqWritable (linuxRseqOf k tid) k ∧
    k.sig.pending tid &&& sigBit 11 = 0#64 ∧ k'.sig.pending tid &&& sigBit 11 ≠ 0#64 := by
  obtain ⟨s, k0, tid, -⟩ := B5Witness.linuxLaunch_init_admits
  let k := kRseq k0 (fun _ => none)
  have hnw : ¬ RseqWritable (linuxRseqOf k tid) k := by
    intro hw
    obtain ⟨r, hr, -⟩ := hw 0#64 ⟨⟨0#64, 4⟩, by simp [linuxRseq], 0, by decide, by decide⟩
    cases hr
  let ss : SigState := { k.sig with
    pending := fun t => if t = tid then k.sig.pending t ||| sigBit 11 else k.sig.pending t
    action := fun n => if n = 11 then { k.sig.action 11 with handler := sigDfl }
      else k.sig.action n }
  have seg : SilentSegv (space.setResidency k k.stored k.lazyFree) (withSig k ss) tid := by
    refine ⟨⟨ss, rfl, rfl, rfl, rfl, fun _ _ => rfl, .inl rfl, fun n hn => ?_⟩, ?_⟩
    · show (if n = 11 then _ else _) = _
      rw [ite_eq_right_iff.mpr (fun x => absurd x hn)]; rfl
    · show (if (11 : Nat) = 11 then { k.sig.action 11 with handler := sigDfl }
        else k.sig.action 11).handler = _
      simp [k, kRseq, sigBit, space]
  refine ⟨uNone (userSide s), k, tid, withSig k ss,
    ⟨upd_refl _, ⟨k.stored, k.lazyFree, fun h => (hnw h).elim, fun _ => ⟨seg, rfl⟩⟩,
      fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ h => h⟩, hnw, ?_, ?_⟩
  · simp [k, kRseq]
  · simp [withSig, ss, k, kRseq, sigBit]

end OSWitness.Linux
end
