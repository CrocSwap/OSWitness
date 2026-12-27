/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.SigFacts
/-!
# B4: positive witness for handler delivery (boss freeze requirement; E2 SIGSEGV handler path)

`handlerEntry_admits`: for any thread state whose signal `n` has a function handler, `HandlerEntry`
admits an outcome: the frame written field by field (`writeFields`), the registers set for the
handler, the mask, action and alternate stack updated, the instance dequeued. Built on
`frameFields_disjoint`: the frame fields are ordered and do not overlap.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
namespace B4Witness
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- Does field `f` hold byte offset `o`? -/
private def coversAt (o : Nat) (f : FrameField) : Bool := decide (f.off ≤ o ∧ o < f.off + f.width)

/-- Memory with `fs` written at `base`, byte values from `fv`; other bytes from `m`. -/
private def writeFields (fv : FrameField → Nat) (fs : List FrameField) (base : VA)
    (m : VA → Option (BitVec 8)) : VA → Option (BitVec 8) := fun va =>
  match fs.find? (coversAt (va - base).toNat) with
  | some f => some (BitVec.ofNat 8 (fv f / 256 ^ ((va - base).toNat - f.off)))
  | none => m va

/-- The fields are in increasing order and do not overlap. -/
private def FieldsDisjoint (fs : List FrameField) : Prop := fs.Pairwise (fun f g => f.off + f.width ≤ g.off)

private theorem find_field {fs : List FrameField} (hd : FieldsDisjoint fs) {f : FrameField} (hf : f ∈ fs)
    {j : Nat} (hj : j < f.width) : fs.find? (coversAt (f.off + j)) = some f := by
  induction fs with
  | nil => cases hf
  | cons g gs ih =>
    unfold FieldsDisjoint at hd
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.1 hf with rfl | hf'
    · have : coversAt (f.off + j) f = true := by simp [coversAt]; omega
      simp [this]
    · have hg := hd.1 f hf'
      have : coversAt (f.off + j) g = false := by simp [coversAt]; omega
      simp only [List.find?_cons, this]
      exact ih hd.2 hf'

private theorem writeFields_field (fv : FrameField → Nat) {fs : List FrameField} (hd : FieldsDisjoint fs)
    (hb : ∀ f ∈ fs, f.off + f.width < 2 ^ 64) (base : VA) (m : VA → Option (BitVec 8))
    {f : FrameField} (hf : f ∈ fs) :
    WritesLE (writeFields fv fs base m) (base + BitVec.ofNat 64 f.off) f.width (fv f) := by
  intro j hj
  have hbf := hb f hf
  have ho : (base + BitVec.ofNat 64 f.off + BitVec.ofNat 64 j - base).toNat = f.off + j := by
    bv_omega
  simp only [writeFields, ho, find_field hd hf hj, Nat.add_sub_cancel_left]

private theorem writeFields_outside (fv : FrameField → Nat) (fs : List FrameField) (base : VA)
    (m : VA → Option (BitVec 8)) {va : VA} (hn : ∀ f ∈ fs, ¬ f.Covers base va) :
    writeFields fv fs base m va = m va := by
  unfold writeFields
  cases h : fs.find? (coversAt (va - base).toNat) with
  | none => rfl
  | some f =>
    exfalso
    have hf := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [coversAt, decide_eq_true_eq] at hp
    apply hn f hf
    refine ⟨(va - base).toNat - f.off, by omega, ?_⟩
    rw [Nat.add_sub_cancel' hp.1]
    bv_omega

private theorem frameWritten_of (fv : FrameField → Nat) {fs : List FrameField} (hd : FieldsDisjoint fs)
    (hb : ∀ f ∈ fs, f.off + f.width < 2 ^ 64) (hv : ∀ f ∈ fs, ∀ v, f.val = some v → fv f = v)
    (base : VA) (m : VA → Option (BitVec 8)) : FrameWritten fs base m (writeFields fv fs base m) := by
  refine ⟨fun f hf v hfv => hv f hf v hfv ▸ writeFields_field fv hd hb base m hf, ?_,
    fun va hn => writeFields_outside fv fs base m fun f hf => hn f hf va rfl⟩
  intro f hf j hj
  have hbf := hb f hf
  have e : base + BitVec.ofNat 64 (f.off + j) = base + BitVec.ofNat 64 f.off + BitVec.ofNat 64 j := by
    bv_omega
  rw [e, writeFields_field fv hd hb base m hf j hj]
  simp

/-- Offsets and widths of the frame fields. -/
private def frameLayout (fs : List FrameField) : List (Nat × Nat) := fs.map (fun f => (f.off, f.width))

/-- The concrete layout (siginfo present, ESR record present). -/
private def layoutC (si esr sv : Bool) : List (Nat × Nat) :=
  (if si then [(0, 4), (4, 124)] else []) ++
  [(128, 8), (136, 8), (144, 8), (152, 4), (160, 8), (168, 8), (304, 8)] ++
  (List.finRange 31).map (fun j => (312 + 8 * j.val, 8)) ++
  [(560, 8), (568, 8), (576, 8), (592, 4), (596, 4), (600, 4), (604, 4)] ++
  (List.finRange 32).map (fun j => (608 + 16 * j.val, 16)) ++
  (if esr then [(1120, 4), (1124, 4), (1128, 8)] else []) ++
  (let s := if esr then 1136 else 1120
   if sv then
     [(s, 4), (s + 4, 4), (s + 8, 2), (s + 10, 2), (s + 12, 4)] ++
     (List.finRange 32).map (fun j => (s + 16 + 16 * j.val, 16)) ++
     [(s + 528, 32), (s + 560, 2), (s + sveLiveSize, 8)]
   else [(s, 4), (s + 4, 4), (s + 8, 2), (s + 10, 2), (s + 12, 4), (s + 16, 8)]) ++
  [(frameBytes, 8), (frameBytes + 8, 8)]

private theorem frameLayout_eq (sig : Nat) (d : Disposition) (r : UserRegs) (a : AltStack)
    (old : BitVec 64) (esr sv : Bool) :
    frameLayout (frameFields sig d r a old esr sv) = layoutC (hasFlag d saSiginfo) esr sv := by
  cases h : hasFlag d saSiginfo <;> cases esr <;> cases sv <;>
    simp only [frameLayout, frameFields, layoutC, h, List.map_append, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil, ite_true, ite_false, Bool.false_eq_true]

/-! One kernel-checked lemma per layout (siginfo, ESR record, live SVE), so no single check is
large. -/
private theorem layoutC_pw_fff :
    (layoutC false false false).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by decide +kernel
private theorem layoutC_bd_fff : ∀ p ∈ layoutC false false false, p.1 + p.2 ≤ 4704 := by decide +kernel
private theorem layoutC_pw_fft :
    (layoutC false false true).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by decide +kernel
private theorem layoutC_bd_fft : ∀ p ∈ layoutC false false true, p.1 + p.2 ≤ 4704 := by decide +kernel
private theorem layoutC_pw_ftf :
    (layoutC false true false).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by decide +kernel
private theorem layoutC_bd_ftf : ∀ p ∈ layoutC false true false, p.1 + p.2 ≤ 4704 := by decide +kernel
private theorem layoutC_pw_ftt :
    (layoutC false true true).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by decide +kernel
private theorem layoutC_bd_ftt : ∀ p ∈ layoutC false true true, p.1 + p.2 ≤ 4704 := by decide +kernel
private theorem layoutC_pw_tff :
    (layoutC true false false).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by decide +kernel
private theorem layoutC_bd_tff : ∀ p ∈ layoutC true false false, p.1 + p.2 ≤ 4704 := by decide +kernel
private theorem layoutC_pw_tft :
    (layoutC true false true).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by decide +kernel
private theorem layoutC_bd_tft : ∀ p ∈ layoutC true false true, p.1 + p.2 ≤ 4704 := by decide +kernel
private theorem layoutC_pw_ttf :
    (layoutC true true false).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by decide +kernel
private theorem layoutC_bd_ttf : ∀ p ∈ layoutC true true false, p.1 + p.2 ≤ 4704 := by decide +kernel
private theorem layoutC_pw_ttt :
    (layoutC true true true).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by decide +kernel
private theorem layoutC_bd_ttt : ∀ p ∈ layoutC true true true, p.1 + p.2 ≤ 4704 := by decide +kernel

private theorem layoutC_pairwise (si esr sv : Bool) :
    (layoutC si esr sv).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by
  cases si <;> cases esr <;> cases sv
  · exact layoutC_pw_fff
  · exact layoutC_pw_fft
  · exact layoutC_pw_ftf
  · exact layoutC_pw_ftt
  · exact layoutC_pw_tff
  · exact layoutC_pw_tft
  · exact layoutC_pw_ttf
  · exact layoutC_pw_ttt

private theorem layoutC_bound (si esr sv : Bool) : ∀ p ∈ layoutC si esr sv, p.1 + p.2 ≤ 4704 := by
  cases si <;> cases esr <;> cases sv
  · exact layoutC_bd_fff
  · exact layoutC_bd_fft
  · exact layoutC_bd_ftf
  · exact layoutC_bd_ftt
  · exact layoutC_bd_tff
  · exact layoutC_bd_tft
  · exact layoutC_bd_ttf
  · exact layoutC_bd_ttt

private theorem frameFields_disjoint (sig : Nat) (d : Disposition) (r : UserRegs) (a : AltStack)
    (old : BitVec 64) (esr sv : Bool) : FieldsDisjoint (frameFields sig d r a old esr sv) := by
  have h := layoutC_pairwise (hasFlag d saSiginfo) esr sv
  rw [← frameLayout_eq sig d r a old esr sv] at h
  exact List.pairwise_map.1 h

private theorem frameFields_bound (sig : Nat) (d : Disposition) (r : UserRegs) (a : AltStack)
    (old : BitVec 64) (esr sv : Bool) : ∀ f ∈ frameFields sig d r a old esr sv, f.off + f.width < 2 ^ 64 := by
  intro f hf
  have h := layoutC_bound (hasFlag d saSiginfo) esr sv (f.off, f.width)
    (frameLayout_eq sig d r a old esr sv ▸ List.mem_map_of_mem hf)
  simp only at h
  omega

/-- A saved `pstate` word with the thread's NZCV, DIT and SSBS (other bits 0). -/
private def pstateWord (r : UserRegs) : Nat :=
  r.n.toNat * 2 ^ 31 + r.z.toNat * 2 ^ 30 + r.c.toNat * 2 ^ 29 + r.v.toNat * 2 ^ 28 +
    r.dit.toNat * 2 ^ 24 + r.ssbs.toNat * 2 ^ 12 + r.btype.toNat * 2 ^ 10 + r.il.toNat * 2 ^ 20

private theorem bit_of (p i : Nat) (x : BitVec 1) (h : p / 2 ^ i % 2 = x.toNat) (hp : p < 2 ^ 64) :
    (BitVec.ofNat 64 p).extractLsb' i 1 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hp]
  simpa using h

private theorem bits2_of (p i : Nat) (x : BitVec 2) (h : p / 2 ^ i % 4 = x.toNat)
    (hp : p < 2 ^ 64) : (BitVec.ofNat 64 p).extractLsb' i 2 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hp]
  simpa using h

private theorem pstateSaved_of {m : VA → Option (BitVec 8)} {at_ : VA} (r : UserRegs)
    (w : WritesLE m at_ 8 (pstateWord r)) : PstateSaved m at_ r := by
  have hn := r.n.isLt; have hz := r.z.isLt; have hc := r.c.isLt; have hv := r.v.isLt
  have hd := r.dit.isLt; have hs := r.ssbs.isLt; have hb := r.btype.isLt; have hi := r.il.isLt
  have lt : pstateWord r < 2 ^ 64 := by unfold pstateWord; omega
  refine ⟨_, readLE_of_writesLE 8 _ _ (by simpa using lt) w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 8
  · apply BitVec.eq_of_toNat_eq
    have h0 : pstateWord r % 1024 = 0 := by unfold pstateWord; omega
    have h1 : pstateWord r &&& 991 < 1024 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, BitVec.toNat_zero]
    show pstateWord r &&& 991 = 0
    rw [← Nat.mod_eq_of_lt h1, show (1024 : Nat) = 2 ^ 10 by rfl, Nat.and_mod_two_pow,
      ← show (1024 : Nat) = 2 ^ 10 by rfl, h0]
    simp
  all_goals first
    | (apply bit_of _ _ _ _ lt; unfold pstateWord; omega)
    | (apply bits2_of _ _ _ _ lt; unfold pstateWord; omega)

/-- The signal state after handler entry for `n` on `tid` (dequeued from the private set first). -/
private def handlerSig (k : LinuxK) (tid n : Nat) : SigState :=
  let d := k.sig.action n
  let a := k.sig.altStack tid
  let b := sigBit n
  let priv := k.sig.pending tid
  { action := fun m => if m = n then (if hasFlag d saResethand then { d with handler := sigDfl } else d)
      else k.sig.action m
    blocked := fun t => if t = tid then
        k.sig.blocked tid ||| d.mask ||| (if hasFlag d saNodefer then 0#64 else sigBit n)
      else k.sig.blocked t
    pending := fun t => if t = tid then (if priv &&& b ≠ 0#64 then priv &&& ~~~b else priv)
      else k.sig.pending t
    sharedPending := if priv &&& b ≠ 0#64 then k.sig.sharedPending
      else k.sig.sharedPending &&& ~~~b
    altStack := fun t => if t = tid then
        (if a.flags &&& ssAutodisarm ≠ 0#32 then ⟨0#64, 0, ssDisable⟩ else a)
      else k.sig.altStack t }

/-- The frame bytes: stated fields as stated, the saved `pstate` as `pstateWord`, the rest 0. -/
private def frameByteVal (r : UserRegs) (f : FrameField) : Nat :=
  match f.val with
  | some v => v
  | none => if f.off = 576 then pstateWord r else 0

/-- Positive witness (E2 handler path): handler delivery of `n` to `tid` always has an outcome. -/
private theorem handlerEntry_admits_mem (vdso : VA) (u : UserSide) (k : LinuxK) (tid n : Nat)
    (esr sv : Bool) :
    ∃ u' k', HandlerEntry vdso u k tid n u' k' ∧
      u'.mem = writeFields (frameByteVal u.regs)
        (frameFields n (k.sig.action n) u.regs (k.sig.altStack tid) (k.sig.blocked tid) esr sv)
        (frameAt (sigStackTop (k.sig.altStack tid) (k.sig.action n) u.regs.sp)) u.mem := by
  let d := k.sig.action n
  let a := k.sig.altStack tid
  let top := sigStackTop a d u.regs.sp
  let frame := frameAt top
  let fs := frameFields n d u.regs a (k.sig.blocked tid) esr sv
  have hd := frameFields_disjoint n d u.regs a (k.sig.blocked tid) esr sv
  have hb := frameFields_bound n d u.regs a (k.sig.blocked tid) esr sv
  let mem' := writeFields (frameByteVal u.regs) fs frame u.mem
  have wf : ∀ f ∈ fs, WritesLE mem' (frame + BitVec.ofNat 64 f.off) f.width (frameByteVal u.regs f) :=
    fun f hf => writeFields_field _ hd hb frame u.mem hf
  have hnext : frame + BitVec.ofNat 64 frameBytes = nextFrameAt top := by
    simp only [frame, frameAt]; bv_omega
  have m29 : (⟨frameBytes, 8, some (u.regs.gpr 29).toNat⟩ : FrameField) ∈ fs := by simp [fs, frameFields]
  have m30 : (⟨frameBytes + 8, 8, some (u.regs.gpr 30).toNat⟩ : FrameField) ∈ fs := by
    simp [fs, frameFields]
  have m576 : (⟨576, 8, none⟩ : FrameField) ∈ fs := by simp [fs, frameFields]
  have w29 := wf _ m29
  have w30 := wf _ m30
  have w576 := wf _ m576
  simp only [frameByteVal, hnext] at w29 w30 w576
  simp only [ite_true] at w576
  have e30 : frame + BitVec.ofNat 64 (frameBytes + 8) = nextFrameAt top + 8#64 := by
    rw [← hnext]; bv_omega
  rw [e30] at w30
  refine ⟨⟨_, u.map, mem'⟩, withSig k (handlerSig k tid n), ⟨esr, sv, false,
    frameWritten_of _ hd hb (fun f _ v h => by simp [frameByteVal, h]) frame u.mem,
    w29, w30, pstateSaved_of u.regs w576, rfl, rfl, ⟨_, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · unfold Dequeued
    by_cases hp : k.sig.pending tid &&& sigBit n ≠ 0#64
    · simp [withSig, handlerSig, hp]
      intro t ht; simp [ht]
    · simp [withSig, handlerSig, hp]
      intro t ht; simp [ht]
  · simp [withSig, handlerSig]
  · intro t ht; simp [withSig, handlerSig, ht]
  · simp [withSig, handlerSig]
  · intro m hm; simp [withSig, handlerSig, hm]
  · simp [withSig, handlerSig]
  · intro t ht; simp [withSig, handlerSig, ht]

/-- Positive witness (E2 handler path): handler delivery of `n` to `tid` always has an outcome, for
each record shape (`esr`: ESR record; `sv`: live SVE payload). -/
theorem handlerEntry_admits (vdso : VA) (u : UserSide) (k : LinuxK) (tid n : Nat) (esr sv : Bool) :
    ∃ u' k', HandlerEntry vdso u k tid n u' k' :=
  let ⟨u', k', h, _⟩ := handlerEntry_admits_mem vdso u k tid n esr sv
  ⟨u', k', h⟩

/-- Positive witness for runtime-arch's case C (m11-sve): SVE instructions, then a syscall
(`sve_flush_live` zeroes P/FFR but keeps the SVE format), then a fault. The frame carries the live
576-byte SVE record (after the ESR record, at 1136) with P0..P15 and FFR zero. -/
theorem handlerEntry_sve_flushed (vdso : VA) (u : UserSide) (k : LinuxK) (tid n : Nat) :
    ∃ u' k', HandlerEntry vdso u k tid n u' k' ∧
      let frame := frameAt (sigStackTop (k.sig.altStack tid) (k.sig.action n) u.regs.sp)
      readLE u'.mem (frame + BitVec.ofNat 64 (1136 + 4)) 4 = some sveLiveSize ∧
      WritesLE u'.mem (frame + BitVec.ofNat 64 (1136 + 528)) 32 0 ∧
      WritesLE u'.mem (frame + BitVec.ofNat 64 (1136 + 560)) 2 0 := by
  obtain ⟨u', k', h, hm⟩ := handlerEntry_admits_mem vdso u k tid n true true
  refine ⟨u', k', h, ?_⟩
  have hd := frameFields_disjoint n (k.sig.action n) u.regs (k.sig.altStack tid) (k.sig.blocked tid) true true
  have hb := frameFields_bound n (k.sig.action n) u.regs (k.sig.altStack tid) (k.sig.blocked tid) true true
  have ms : (⟨1136 + 4, 4, some sveLiveSize⟩ : FrameField) ∈
      frameFields n (k.sig.action n) u.regs (k.sig.altStack tid) (k.sig.blocked tid) true true := by
    simp [frameFields]
  have mp : (⟨1136 + 528, 32, none⟩ : FrameField) ∈
      frameFields n (k.sig.action n) u.regs (k.sig.altStack tid) (k.sig.blocked tid) true true := by
    simp [frameFields]
  have mf : (⟨1136 + 560, 2, none⟩ : FrameField) ∈
      frameFields n (k.sig.action n) u.regs (k.sig.altStack tid) (k.sig.blocked tid) true true := by
    simp [frameFields]
  have ws := writeFields_field (frameByteVal u.regs) hd hb (frameAt (sigStackTop (k.sig.altStack tid) (k.sig.action n) u.regs.sp)) u.mem ms
  have wp := writeFields_field (frameByteVal u.regs) hd hb (frameAt (sigStackTop (k.sig.altStack tid) (k.sig.action n) u.regs.sp)) u.mem mp
  have wf := writeFields_field (frameByteVal u.regs) hd hb (frameAt (sigStackTop (k.sig.altStack tid) (k.sig.action n) u.regs.sp)) u.mem mf
  simp only [frameByteVal] at ws wp wf
  rw [hm]
  refine ⟨readLE_of_writesLE 4 _ _ (by simp [sveLiveSize]) ws, ?_, ?_⟩
  · simpa using wp
  · simpa using wf

/-- The frame is 16-byte aligned. -/
theorem frameAt_aligned (top : BitVec 64) : (frameAt top).toNat % 16 = 0 := by
  have h : ((top - 16#64) &&& ~~~0xf#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_and, show (16 : Nat) = 2 ^ 4 by rfl, Nat.and_mod_two_pow]
    have : (~~~0xf#64 : BitVec 64).toNat % 2 ^ 4 = 0 := by decide
    rw [this]; simp
  simp only [frameAt, nextFrameAt, frameBytes]
  bv_omega

theorem gpr_field_mem (n : Nat) (d : Disposition) (r : UserRegs) (a : AltStack) (old : BitVec 64)
    (e sv : Bool) (j : Fin 31) :
    (⟨312 + 8 * j.val, 8, some (r.gpr j).toNat⟩ : FrameField) ∈ frameFields n d r a old e sv := by
  unfold frameFields
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩

theorem vlow_field_mem (n : Nat) (d : Disposition) (r : UserRegs) (a : AltStack) (old : BitVec 64)
    (e sv : Bool) (j : Fin 32) :
    (⟨608 + 16 * j.val, 16, some (r.vlow j).toNat⟩ : FrameField) ∈ frameFields n d r a old e sv := by
  unfold frameFields
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩

set_option maxRecDepth 8000 in
/-- Positive witness (E2 handler return): after handler delivery, a handler that leaves its frame
alone and calls `rt_sigreturn` with SP at the frame gets an outcome (any kernel state `kr`; the
alternate stack size is a 64-bit `ss_size`). -/
theorem sigreturn_after_handler {vdso : VA} {u : UserSide} {k : LinuxK} {tid n : Nat}
    {u' : UserSide} {k' : LinuxK} (he : HandlerEntry vdso u k tid n u' k') {ur : UserSide}
    (kr : LinuxK) (hsp : ur.regs.sp = u'.regs.sp) (hmem : ur.mem = u'.mem)
    (hsz : (k.sig.altStack tid).size < 2 ^ 64) : ∃ u'' k'', sigreturnWith ur kr tid u'' k'' := by
  obtain ⟨e, sv, fp, fw, _, _, ps, _, hregs, _⟩ := he
  obtain ⟨p, hp, _, _, _, _, _, _, hvalid⟩ := ps
  have spEq : ur.regs.sp = frameAt (sigStackTop (k.sig.altStack tid) (k.sig.action n) u.regs.sp) := by
    rw [hsp, hregs]
  generalize hF : frameAt (sigStackTop (k.sig.altStack tid) (k.sig.action n) u.regs.sp) = F at spEq fw hp
  have al : F.toNat % 16 = 0 := hF ▸ frameAt_aligned _
  rw [← hmem] at fw hp
  subst spEq
  have rd : ∀ {off w v : Nat}, (⟨off, w, some v⟩ : FrameField) ∈
      frameFields n (k.sig.action n) (frameRegs u.regs fp) (k.sig.altStack tid) (k.sig.blocked tid) e sv → v < 256 ^ w →
      readLE ur.mem (ur.regs.sp + BitVec.ofNat 64 off) w = some v := fun m lt => field_reads fw m lt
  let k'' := withSig kr { kr.sig with
    blocked := fun t => if t = tid then BitVec.ofNat 64 (k.sig.blocked tid).toNat &&& ~~~unblockable else kr.sig.blocked t
    altStack := fun t => if t = tid then
        (match altStackUpdate (kr.sig.altStack tid) (BitVec.ofNat 64 u.regs.sp.toNat)
            (BitVec.ofNat 64 (k.sig.altStack tid).sp.toNat) (BitVec.ofNat 32 (k.sig.altStack tid).flags.toNat) (k.sig.altStack tid).size with
          | .inr a' => a'
          | .inl _ => kr.sig.altStack tid)
      else kr.sig.altStack t }
  let pv := BitVec.ofNat 64 p
  let regs'' : UserRegs := { ur.regs with
      gpr := fun j => BitVec.ofNat 64 (u.regs.gpr j).toNat
      sp := BitVec.ofNat 64 u.regs.sp.toNat
      pc := BitVec.ofNat 64 u.regs.pc.toNat
      n := pv.extractLsb' 31 1
      z := pv.extractLsb' 30 1
      c := pv.extractLsb' 29 1
      v := pv.extractLsb' 28 1
      dit := pv.extractLsb' 24 1
      ssbs := pv.extractLsb' 12 1
      btype := pv.extractLsb' 10 2
      il := 0#1
      vlow := fun j => BitVec.ofNat 128 (u.regs.vlow j).toNat
      fpStatus := BitVec.ofNat 64 (u.regs.fpStatus.toNat % 2 ^ 32)
      fpControl := BitVec.ofNat 64 ((frameRegs u.regs fp).fpControl.toNat % 2 ^ 32) }
  refine ⟨⟨regs'', ur.map, ur.mem⟩, k'', ?_⟩
  unfold sigreturnWith
  refine ⟨al, ?_, (k.sig.blocked tid).toNat, u.regs.sp.toNat, u.regs.pc.toNat, p, u.regs.fpStatus.toNat % 2 ^ 32,
    (frameRegs u.regs fp).fpControl.toNat % 2 ^ 32, fun j => (u.regs.gpr j).toNat, fun j => (u.regs.vlow j).toNat,
    rd (by simp [frameFields]) (by simpa using (k.sig.blocked tid).isLt),
    fun j => rd (gpr_field_mem _ _ _ _ _ _ _ j) (by simpa using (u.regs.gpr j).isLt),
    rd (by simp [frameFields]) (by simpa using u.regs.sp.isLt),
    rd (by simp [frameFields]) (by simpa using u.regs.pc.isLt),
    hp, by simp [validPstate, hvalid],
    rd (by simp [frameFields]) (by simp; omega),
    rd (by simp [frameFields]) (by simp; omega),
    fun j => rd (vlow_field_mem _ _ _ _ _ _ _ j) (by simpa using (u.regs.vlow j).isLt),
    rfl, rfl, rfl, ⟨_, rfl⟩, rfl, rfl, rfl, by simp [k'', withSig], fun t ht => by simp [k'', withSig, ht],
    fun t ht => by simp [k'', withSig, ht], (k.sig.altStack tid).sp.toNat, (k.sig.altStack tid).flags.toNat, (k.sig.altStack tid).size,
    rd (by simp [frameFields]) (by simpa using (k.sig.altStack tid).sp.isLt),
    rd (by simp [frameFields]) (by simpa using (k.sig.altStack tid).flags.isLt),
    rd (by simp [frameFields]) (by simpa using hsz), by simp only [k'', withSig, ↓reduceIte]; split <;> split <;> simp_all⟩
  -- the records
  have m592 := rd (off := 592) (w := 4) (v := fpsimdMagic) (by simp [frameFields]) (by decide)
  have m596 := rd (off := 596) (w := 4) (v := 528) (by simp [frameFields]) (by decide)
  refine ⟨m592, m596, ?_⟩
  cases e <;> cases sv
  · exact Or.inr ⟨by simpa [sveLiveSize] using rd (off := 1120) (w := 4) (v := sveMagic) (by simp [frameFields, sveLiveSize]) (by decide), by simpa [sveLiveSize] using rd (off := 1128) (w := 2) (v := 16) (by simp [frameFields, sveLiveSize]) (by decide), Or.inl ⟨by simpa [sveLiveSize] using rd (off := 1124) (w := 4) (v := 16) (by simp [frameFields, sveLiveSize]) (by decide), by simpa [sveLiveSize] using rd (off := 1136) (w := 8) (v := 0) (by simp [frameFields, sveLiveSize]) (by decide)⟩⟩
  · exact Or.inr ⟨by simpa [sveLiveSize] using rd (off := 1120) (w := 4) (v := sveMagic) (by simp [frameFields, sveLiveSize]) (by decide), by simpa [sveLiveSize] using rd (off := 1128) (w := 2) (v := 16) (by simp [frameFields, sveLiveSize]) (by decide), Or.inr ⟨by simpa [sveLiveSize] using rd (off := 1124) (w := 4) (v := 576) (by simp [frameFields, sveLiveSize]) (by decide), by simpa [sveLiveSize] using rd (off := 1696) (w := 8) (v := 0) (by simp [frameFields, sveLiveSize]) (by decide)⟩⟩
  · exact Or.inl ⟨by simpa [sveLiveSize] using rd (off := 1120) (w := 4) (v := esrMagic) (by simp [frameFields, sveLiveSize]) (by decide), by simpa [sveLiveSize] using rd (off := 1124) (w := 4) (v := 16) (by simp [frameFields, sveLiveSize]) (by decide),
      ⟨by simpa [sveLiveSize] using rd (off := 1136) (w := 4) (v := sveMagic) (by simp [frameFields, sveLiveSize]) (by decide), by simpa [sveLiveSize] using rd (off := 1144) (w := 2) (v := 16) (by simp [frameFields, sveLiveSize]) (by decide), Or.inl ⟨by simpa [sveLiveSize] using rd (off := 1140) (w := 4) (v := 16) (by simp [frameFields, sveLiveSize]) (by decide), by simpa [sveLiveSize] using rd (off := 1152) (w := 8) (v := 0) (by simp [frameFields, sveLiveSize]) (by decide)⟩⟩⟩
  · exact Or.inl ⟨by simpa [sveLiveSize] using rd (off := 1120) (w := 4) (v := esrMagic) (by simp [frameFields, sveLiveSize]) (by decide), by simpa [sveLiveSize] using rd (off := 1124) (w := 4) (v := 16) (by simp [frameFields, sveLiveSize]) (by decide),
      ⟨by simpa [sveLiveSize] using rd (off := 1136) (w := 4) (v := sveMagic) (by simp [frameFields, sveLiveSize]) (by decide), by simpa [sveLiveSize] using rd (off := 1144) (w := 2) (v := 16) (by simp [frameFields, sveLiveSize]) (by decide), Or.inr ⟨by simpa [sveLiveSize] using rd (off := 1140) (w := 4) (v := 576) (by simp [frameFields, sveLiveSize]) (by decide), by simpa [sveLiveSize] using rd (off := 1712) (w := 8) (v := 0) (by simp [frameFields, sveLiveSize]) (by decide)⟩⟩⟩

/-- Positive witness: Linux delivery of any signal to any thread has an outcome (handler entry, or
the no-handler drop). -/
theorem deliver_admits (vdso : VA) (u : UserSide) (k : LinuxK) (tid : Nat) (s : Signal) :
    ∃ u' k', (linuxSignals vdso).deliver u k tid s u' k' := by
  show ∃ u' k', deliverWith vdso u k tid s u' k'
  unfold deliverWith
  by_cases hd : (k.sig.action s.num).handler = sigDfl ∨ (k.sig.action s.num).handler = sigIgn
  · simp only [hd, ite_true]
    refine ⟨u, withSig k { k.sig with
      pending := fun t => if t = tid then
          (if k.sig.pending tid &&& sigBit s.num ≠ 0#64 then k.sig.pending tid &&& ~~~sigBit s.num
           else k.sig.pending tid) else k.sig.pending t
      sharedPending := if k.sig.pending tid &&& sigBit s.num ≠ 0#64 then k.sig.sharedPending
        else k.sig.sharedPending &&& ~~~sigBit s.num }, rfl, ⟨_, rfl⟩, ?_, rfl, rfl, rfl⟩
    unfold Dequeued
    by_cases hp : k.sig.pending tid &&& sigBit s.num ≠ 0#64
    · simp [withSig, hp]
      intro t ht; simp [ht]
    · simp [withSig, hp]
      intro t ht; simp [ht]
  · simp only [hd, ite_false]
    exact handlerEntry_admits vdso u k tid s.num false false

/-- Positive witness (E2 handler return) at the `SignalSpec` level. -/
theorem linux_sigreturn_after_handler {vdso : VA} {u : UserSide} {k : LinuxK} {tid n : Nat}
    {u' : UserSide} {k' : LinuxK} (he : HandlerEntry vdso u k tid n u' k') {ur : UserSide}
    (kr : LinuxK) (hsp : ur.regs.sp = u'.regs.sp) (hmem : ur.mem = u'.mem)
    (hsz : (k.sig.altStack tid).size < 2 ^ 64) :
    ∃ u'' k'', (linuxSignals vdso).sigreturn ur kr tid u'' k'' :=
  sigreturn_after_handler he kr hsp hmem hsz

/-- Positive witness (F11): dequeuing any signal of any thread has an outcome. -/
theorem dequeue_admits (vdso : VA) (k : LinuxK) (tid : Nat) (s : Signal) :
    ∃ k', (linuxSignals vdso).dequeue k tid s k' := by
  let d := k.sig.action s.num
  let priv := k.sig.pending tid
  let b := sigBit s.num
  refine ⟨withSig k { k.sig with
      action := fun m => if m = s.num then
          (if hasFlag d saResethand then { d with handler := sigDfl } else d) else k.sig.action m
      pending := fun t => if t = tid then (if priv &&& b ≠ 0#64 then priv &&& ~~~b else priv)
        else k.sig.pending t
      sharedPending := if priv &&& b ≠ 0#64 then k.sig.sharedPending
        else k.sig.sharedPending &&& ~~~b }, ⟨_, rfl⟩, ?_, by simp [withSig, d],
      fun m hm => by simp [withSig, hm], rfl, rfl⟩
  unfold Dequeued
  by_cases hp : k.sig.pending tid &&& sigBit s.num ≠ 0#64
  · simp [withSig, priv, b, hp]
    intro t ht; simp [ht]
  · simp [withSig, priv, b, hp]
    intro t ht; simp [ht]

/-- Positive witness (F11-1): a failed frame setup that wrote nothing is admitted. -/
theorem frameFailWrites_admits (vdso : VA) (u : UserSide) (k : LinuxK) (tid : Nat) (s : Signal) :
    (linuxSignals vdso).frameFailWrites u k tid s u := by
  show frameFailWritesWith u k tid s u
  refine ⟨rfl, fun va _ => ?_, fun va => Or.inl rfl, fun va _ => rfl⟩
  cases h : u.map va with
  | none => exact Or.inl rfl
  | some m => exact Or.inr (Or.inr ⟨m, m, rfl, rfl, rfl, rfl, rfl, rfl⟩)

end B4Witness
end OSWitness.Linux
end
