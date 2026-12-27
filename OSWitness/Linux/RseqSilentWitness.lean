/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Faults
public import OSWitness.Linux.LawsC4Facts
/-!
# Witnesses for the arms of `silentWith` (Doug D2276, D4701)

A silent event stores to the thread's rseq kernel fields with `put_user`. `linuxOS_silent_rseq_ok`:
the `struct rseq` at 0 lies in a writable region, and the event keeps the kernel state (the
residency change of the identity). `linuxOS_silent_rseq_segv`: no region maps it, so the store fails
and the event forces `SIGSEGV`: the kernel state gains SIGSEGV pending for the thread.
`linuxOS_silent_rseq_segv_in_cs`: the same inside a named critical section, with the PC kept (burn-5
C2). `linuxOS_silent_rseq_untouched`: no region maps it and nothing happens, because the thread was not switched
out (D4701). The first two start from a launch state with a registration at 0, all user memory unreadable (so no critical section is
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

/-- The SIGSEGV arm from any user side `u` that the silent event may keep: with no region mapping
the `struct rseq`, the event is admitted keeping `u`, and it leaves SIGSEGV newly pending. -/
private theorem segv_of (k0 : LinuxK) (tid : Nat) (u : UserSide)
    (hu : RseqUpdate (some (linuxRseq 0#64)) u u) : ∃ k',
    (linuxOS vvar vdso fa).faults.silent u (kRseq k0 (fun _ => none)) tid u k' ∧
    ¬ RseqWritable (linuxRseqOf (kRseq k0 (fun _ => none)) tid) (kRseq k0 (fun _ => none)) ∧
    (kRseq k0 (fun _ => none)).sig.pending tid &&& sigBit 11 = 0#64 ∧
    k'.sig.pending tid &&& sigBit 11 ≠ 0#64 := by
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
  refine ⟨withSig k ss,
    ⟨hu, ⟨k.stored, k.lazyFree, fun h => (hnw h).elim, fun _ => ⟨.inr seg, rfl⟩⟩,
      fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ h => h⟩, hnw, ?_, ?_⟩
  · simp [k, kRseq]
  · simp [withSig, ss, k, kRseq, sigBit]

/-- **SIGSEGV arm.** A registered `struct rseq` that no region maps: the silent event is admitted,
its premise `¬ RseqWritable` holds, and it leaves SIGSEGV pending for the thread
(`force_sig(SIGSEGV)`), which was not pending before. -/
theorem linuxOS_silent_rseq_segv : ∃ u k tid k',
    (linuxOS vvar vdso fa).faults.silent u k tid u k' ∧
    ¬ RseqWritable (linuxRseqOf k tid) k ∧
    k.sig.pending tid &&& sigBit 11 = 0#64 ∧ k'.sig.pending tid &&& sigBit 11 ≠ 0#64 := by
  obtain ⟨s, k0, tid, -⟩ := B5Witness.linuxLaunch_init_admits
  obtain ⟨k', h⟩ := segv_of vvar vdso fa k0 tid _ (upd_refl (userSide s))
  exact ⟨_, _, tid, k', h⟩

/-- **Nothing happens (D4701).** No region maps the registered `struct rseq`, and the silent event keeps the
user side and the kernel state, with no SIGSEGV: Linux does not touch the area if the thread was not
switched out (`kernel/rseq.c:298`). -/
theorem linuxOS_silent_rseq_untouched : ∃ u k tid,
    (linuxOS vvar vdso fa).faults.silent u k tid u k ∧ ¬ RseqWritable (linuxRseqOf k tid) k ∧
    k.sig.pending tid &&& sigBit 11 = 0#64 := by
  obtain ⟨s, k0, tid, -⟩ := B5Witness.linuxLaunch_init_admits
  obtain ⟨_, _, hnw, hp, -⟩ := segv_of vvar vdso fa k0 tid _ (upd_refl (userSide s))
  let k := kRseq k0 (fun _ => none)
  exact ⟨uNone (userSide s), k, tid,
    ⟨upd_refl _, ⟨k.stored, k.lazyFree, fun h => (hnw h).elim,
      fun _ => ⟨.inl ⟨rfl, fun _ _ _ _ => rfl⟩, rfl⟩⟩, fun _ _ => .inl rfl, fun _ _ => .inl rfl,
      fun _ h => h⟩, hnw, hp⟩

/-- User memory naming a critical section: `rseq_cs` (offset 8) is `0x40`, and the `struct rseq_cs`
there has `start_ip` 0, `post_commit_offset` 64 and `abort_ip` 128. -/
private def csMem : VA → Option (BitVec 8) := fun va =>
  some (if va = 8#64 ∨ va = 0x50#64 then 0x40#8 else if va = 0x58#64 then 0x80#8 else 0#8)

private theorem crit_cs : (linuxRseq 0#64).critical csMem = some (0, 64, 128) := by decide

/-- **SIGSEGV arm inside a critical section (burn-5 C2).** The thread is at PC 16, inside the named
section `[0, 64)` with abort address 128, and the `struct rseq` is not writable: the silent event is
admitted with the registers kept (PC not redirected, as when the 7.0 fixup fails before
`instruction_pointer_set`), and SIGSEGV is newly pending. Before C2, `RseqUpdate` forced PC to 128
here, so this run was not admitted. -/
theorem linuxOS_silent_rseq_segv_in_cs : ∃ u k tid k' start len abort,
    (linuxOS vvar vdso fa).faults.silent u k tid u k' ∧
    linuxRseqOf k tid = some (linuxRseq 0#64) ∧
    (linuxRseq 0#64).critical u.mem = some (start, len, abort) ∧
    start ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < start + len ∧ BitVec.ofNat 64 abort ≠ u.regs.pc ∧
    ¬ RseqWritable (linuxRseqOf k tid) k ∧
    k.sig.pending tid &&& sigBit 11 = 0#64 ∧ k'.sig.pending tid &&& sigBit 11 ≠ 0#64 := by
  obtain ⟨s, k0, tid, -⟩ := B5Witness.linuxLaunch_init_admits
  let u : UserSide := { userSide s with regs := { (userSide s).regs with pc := 16#64 }, mem := csMem }
  have hu : RseqUpdate (some (linuxRseq 0#64)) u u := by
    refine ⟨fun _ _ => rfl, rfl, fun _ _ => .inl fun _ _ => rfl, ?_⟩
    show (match (linuxRseq 0#64).critical csMem with
      | some (start, len, abort) =>
          if start ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < start + len then
            u.regs = { u.regs with pc := BitVec.ofNat 64 abort } ∨ u.regs = u.regs
          else u.regs = u.regs
      | none => u.regs = u.regs)
    rw [crit_cs]
    split <;> (try split) <;> simp
  obtain ⟨k', hs, hnw, h0, h1⟩ := segv_of vvar vdso fa k0 tid u hu
  exact ⟨u, _, tid, k', 0, 64, 128, hs, rfl, crit_cs,
    (by show (0 : Nat) ≤ (16#64 : BitVec 64).toNat; decide),
    (by show (16#64 : BitVec 64).toNat < 0 + 64; decide),
    (by show BitVec.ofNat 64 128 ≠ (16#64 : BitVec 64); decide), hnw, h0, h1⟩

/-- **Writable arm inside a critical section** (`RseqRedirect` is not vacuous). The thread is at
PC 16, inside the named section `[0, 64)` with abort address 128, and the `struct rseq` is in a
writable region: the silent event is admitted with PC moved to 128 and the kernel state kept. -/
theorem linuxOS_silent_rseq_redirect : ∃ u k tid u',
    (linuxOS vvar vdso fa).faults.silent u k tid u' k ∧
    linuxRseqOf k tid = some (linuxRseq 0#64) ∧ (linuxRseq 0#64).critical u.mem = some (0, 64, 128) ∧ u.regs.pc = 16#64 ∧
    u'.regs = { u.regs with pc := 128#64 } ∧ RseqWritable (linuxRseqOf k tid) k := by
  obtain ⟨s, k0, tid, -⟩ := B5Witness.linuxLaunch_init_admits
  let k := kRseq k0 (fun _ => some ⟨protPerms 3#64, .anon⟩)
  let u : UserSide := { userSide s with regs := { (userSide s).regs with pc := 16#64 }, mem := csMem }
  let u' : UserSide := { u with regs := { u.regs with pc := 128#64 } }
  have hw : RseqWritable (linuxRseqOf k tid) k :=
    rseqWritable_linux _ _ fun _ _ => ⟨_, rfl, by decide⟩
  have hin : 0 ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < 0 + 64 :=
    ⟨by show (0 : Nat) ≤ (16#64 : BitVec 64).toNat; decide,
      by show (16#64 : BitVec 64).toNat < 0 + 64; decide⟩
  have hu : RseqUpdate (some (linuxRseq 0#64)) u u' := by
    refine ⟨fun _ _ => rfl, rfl, fun _ _ => .inl fun _ _ => rfl, ?_⟩
    show (match (linuxRseq 0#64).critical csMem with
      | some (start, len, abort) =>
          if start ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < start + len then
            u'.regs = { u.regs with pc := BitVec.ofNat 64 abort } ∨ u'.regs = u.regs
          else u'.regs = u.regs
      | none => u'.regs = u.regs)
    rw [crit_cs]
    exact (if_pos hin).mpr (.inl rfl)
  have hr : RseqRedirect (linuxRseqOf k tid) u u' := by
    show (match (linuxRseq 0#64).critical csMem with
      | some (start, len, abort) =>
          start ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < start + len →
            u'.regs = { u.regs with pc := BitVec.ofNat 64 abort }
      | none => True)
    rw [crit_cs]
    exact fun _ => rfl
  exact ⟨u, k, tid, u',
    ⟨hu, ⟨k.stored, k.lazyFree, silentK_of_writable _ hw hr⟩, fun _ _ => .inl rfl,
      fun _ _ => .inl rfl, fun _ h => h⟩, rfl, crit_cs, rfl, rfl, hw⟩

end OSWitness.Linux
end
