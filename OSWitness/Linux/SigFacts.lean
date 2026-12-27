/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.SigReturn
/-!
# C4 for Linux: delivery and `rt_sigreturn` facts

The round trip: a handler that leaves its frame alone and returns with SP at the frame (as the vDSO
trampoline does) gets back the interrupted thread's PC, SP and blocked set.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem readLE_of_writesLE {m : VA → Option (BitVec 8)} :
    ∀ (n : Nat) (va : VA) (v : Nat), v < 256 ^ n → WritesLE m va n v → readLE m va n = some v
  | 0, va, v, hv, _ => by simp at hv; subst hv; rfl
  | n + 1, va, v, hv, hw => by
    have h0 : m va = some (BitVec.ofNat 8 v) := by
      have := hw 0 (by omega); simpa using this
    have hr : WritesLE m (va + 1#64) n (v / 256) := by
      intro j hj
      have := hw (j + 1) (by omega)
      rw [show va + 1#64 + BitVec.ofNat 64 j = va + BitVec.ofNat 64 (j + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_comm]]
      rw [this, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    have hlt : v / 256 < 256 ^ n := by
      rw [Nat.pow_succ] at hv; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)
    have ih := readLE_of_writesLE n (va + 1#64) (v / 256) hlt hr
    simp only [readLE, h0, ih, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    congr 1
    simp [BitVec.toNat_ofNat]
    omega

/-- A stated field of a written frame reads back. -/
theorem field_reads {fs : List FrameField} {base : VA} {m m' : VA → Option (BitVec 8)}
    (h : FrameWritten fs base m m') {off w v : Nat} (mem : (⟨off, w, some v⟩ : FrameField) ∈ fs)
    (lt : v < 256 ^ w) : readLE m' (base + BitVec.ofNat 64 off) w = some v :=
  readLE_of_writesLE w _ v lt (h.1 _ mem v rfl)

theorem mask_field_mem (n : Nat) (d : Disposition) (r : UserRegs) (a : AltStack)
    (old : BitVec 64) (e sv : Bool) : (⟨168, 8, some old.toNat⟩ : FrameField) ∈ frameFields n d r a old e sv := by
  simp [frameFields]

theorem pc_field_mem (n : Nat) (d : Disposition) (r : UserRegs) (a : AltStack)
    (old : BitVec 64) (e sv : Bool) : (⟨568, 8, some r.pc.toNat⟩ : FrameField) ∈ frameFields n d r a old e sv := by
  simp [frameFields]

theorem sp_field_mem (n : Nat) (d : Disposition) (r : UserRegs) (a : AltStack)
    (old : BitVec 64) (e sv : Bool) : (⟨560, 8, some r.sp.toNat⟩ : FrameField) ∈ frameFields n d r a old e sv := by
  simp [frameFields]

/-- Round trip: delivery; the handler runs and calls `rt_sigreturn` at a state `ur` with SP back at
the frame and the memory as delivery left it (any kernel state `kr` in between). -/
theorem roundtrip {vdso : VA} {u : UserSide} {k : LinuxK} {tid n : Nat} {u' : UserSide}
    {k' : LinuxK} {ur : UserSide} {kr : LinuxK} {u'' : UserSide} {k'' : LinuxK}
    (he : HandlerEntry vdso u k tid n u' k')
    (hsp0 : ur.regs.sp = u'.regs.sp) (hmem : ur.mem = u'.mem)
    (hs : sigreturnWith ur kr tid u'' k'') :
    u''.regs.pc = u.regs.pc ∧ u''.regs.sp = u.regs.sp ∧
      k''.sig.blocked tid = k.sig.blocked tid &&& ~~~unblockable := by
  obtain ⟨e, sv, fp, fw, _, _, _, _, hregs, _⟩ := he
  obtain ⟨_, _, mask, sp, pc, ps, fpsr, fpcr, g, v, hmask, _, hsp, hpc, _, _, _, _, _, _, _, hr,
    _, _, _, _, hb, _⟩ := hs
  have spEq : u'.regs.sp = frameAt (sigStackTop (k.sig.altStack tid) (k.sig.action n) u.regs.sp) := by
    rw [hregs]
  simp only at hmask hsp hpc hr hb
  rw [hsp0, spEq, hmem] at hmask hsp hpc
  have m1 := field_reads fw (mask_field_mem _ _ _ _ _ _ _) (BitVec.isLt _)
  have m2 := field_reads fw (pc_field_mem _ _ _ _ _ _ _) (BitVec.isLt _)
  have m3 := field_reads fw (sp_field_mem _ _ _ _ _ _ _) (BitVec.isLt _)
  rw [m1] at hmask; rw [m2] at hpc; rw [m3] at hsp
  cases hmask; cases hpc; cases hsp
  refine ⟨?_, ?_, ?_⟩
  · rw [hr]; simp
  · rw [hr]; simp
  · rw [hb]; simp

end OSWitness.Linux
end
