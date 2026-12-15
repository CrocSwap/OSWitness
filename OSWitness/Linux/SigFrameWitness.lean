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
    fun va hn => writeFields_outside fv fs base m hn⟩
  intro f hf j hj
  have hbf := hb f hf
  have e : base + BitVec.ofNat 64 (f.off + j) = base + BitVec.ofNat 64 f.off + BitVec.ofNat 64 j := by
    bv_omega
  rw [e, writeFields_field fv hd hb base m hf j hj]
  simp

/-- Offsets and widths of the frame fields. -/
private def frameLayout (fs : List FrameField) : List (Nat × Nat) := fs.map (fun f => (f.off, f.width))

/-- The concrete layout (siginfo present, ESR record present). -/
private def layoutC (si esr : Bool) : List (Nat × Nat) :=
  (if si then [(0, 4), (4, 124)] else []) ++
  [(128, 8), (136, 8), (144, 8), (152, 4), (160, 8), (168, 8), (304, 8)] ++
  (List.finRange 31).map (fun j => (312 + 8 * j.val, 8)) ++
  [(560, 8), (568, 8), (576, 8), (592, 4), (596, 4), (600, 4), (604, 4)] ++
  (List.finRange 32).map (fun j => (608 + 16 * j.val, 16)) ++
  (if esr then [(1120, 4), (1124, 4), (1128, 8)] else []) ++
  (let s := if esr then 1136 else 1120
   [(s, 4), (s + 4, 4), (s + 8, 2), (s + 10, 2), (s + 12, 4), (s + 16, 8)]) ++
  [(frameBytes, 8), (frameBytes + 8, 8)]

private theorem frameLayout_eq (sig : Nat) (d : Disposition) (r : UserRegs) (a : AltStack)
    (old : BitVec 64) (esr : Bool) :
    frameLayout (frameFields sig d r a old esr) = layoutC (hasFlag d saSiginfo) esr := by
  cases h : hasFlag d saSiginfo <;> cases esr <;>
    simp only [frameLayout, frameFields, layoutC, h, List.map_append, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil, ite_true, ite_false, Bool.false_eq_true]

private theorem layoutC_pairwise (si esr : Bool) :
    (layoutC si esr).Pairwise (fun p q => p.1 + p.2 ≤ q.1) := by
  cases si <;> cases esr <;> decide

private theorem layoutC_bound (si esr : Bool) : ∀ p ∈ layoutC si esr, p.1 + p.2 ≤ 4704 := by
  cases si <;> cases esr <;> decide

private theorem frameFields_disjoint (sig : Nat) (d : Disposition) (r : UserRegs) (a : AltStack)
    (old : BitVec 64) (esr : Bool) : FieldsDisjoint (frameFields sig d r a old esr) := by
  have h := layoutC_pairwise (hasFlag d saSiginfo) esr
  rw [← frameLayout_eq sig d r a old esr] at h
  exact List.pairwise_map.1 h

private theorem frameFields_bound (sig : Nat) (d : Disposition) (r : UserRegs) (a : AltStack)
    (old : BitVec 64) (esr : Bool) : ∀ f ∈ frameFields sig d r a old esr, f.off + f.width < 2 ^ 64 := by
  intro f hf
  have h := layoutC_bound (hasFlag d saSiginfo) esr (f.off, f.width)
    (frameLayout_eq sig d r a old esr ▸ List.mem_map_of_mem hf)
  simp only at h
  omega

/-- A saved `pstate` word with the thread's NZCV, DIT and SSBS (other bits 0). -/
private def pstateWord (r : UserRegs) : Nat :=
  r.n.toNat * 2 ^ 31 + r.z.toNat * 2 ^ 30 + r.c.toNat * 2 ^ 29 + r.v.toNat * 2 ^ 28 +
    r.dit.toNat * 2 ^ 24 + r.ssbs.toNat * 2 ^ 12

private theorem bit_of (p i : Nat) (x : BitVec 1) (h : p / 2 ^ i % 2 = x.toNat) (hp : p < 2 ^ 64) :
    (BitVec.ofNat 64 p).extractLsb' i 1 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hp]
  simpa using h

private theorem pstateSaved_of {m : VA → Option (BitVec 8)} {at_ : VA} (r : UserRegs)
    (w : WritesLE m at_ 8 (pstateWord r)) : PstateSaved m at_ r := by
  have hn := r.n.isLt; have hz := r.z.isLt; have hc := r.c.isLt; have hv := r.v.isLt
  have hd := r.dit.isLt; have hs := r.ssbs.isLt
  have lt : pstateWord r < 2 ^ 64 := by unfold pstateWord; omega
  refine ⟨_, readLE_of_writesLE 8 _ _ (by simpa using lt) w, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply bit_of _ _ _ _ lt <;> unfold pstateWord <;> omega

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
theorem handlerEntry_admits (vdso : VA) (u : UserSide) (k : LinuxK) (tid n : Nat) (esr : Bool) :
    ∃ u' k', HandlerEntry vdso u k tid n u' k' := by
  let d := k.sig.action n
  let a := k.sig.altStack tid
  let top := sigStackTop a d u.regs.sp
  let frame := frameAt top
  let fs := frameFields n d u.regs a (k.sig.blocked tid) esr
  have hd := frameFields_disjoint n d u.regs a (k.sig.blocked tid) esr
  have hb := frameFields_bound n d u.regs a (k.sig.blocked tid) esr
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
  refine ⟨⟨_, u.map, mem'⟩, withSig k (handlerSig k tid n), esr,
    frameWritten_of _ hd hb (fun f _ v h => by simp [frameByteVal, h]) frame u.mem,
    w29, w30, pstateSaved_of u.regs w576, rfl, rfl, ⟨_, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

end OSWitness.Linux
end
