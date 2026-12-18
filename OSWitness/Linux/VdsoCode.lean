/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.VdsoWindows

public section
namespace OSWitness.Linux
set_option autoImplicit false

private theorem drop_words (ws : List (BitVec 32)) (n : Nat) :
    (ws.drop n).flatMap leBytes = (ws.flatMap leBytes).drop (4 * n) := by
  induction n generalizing ws with
  | zero => simp
  | succ n ih =>
    cases ws with
    | nil => simp
    | cons w ws =>
      have step : ((leBytes w) ++ ws.flatMap leBytes).drop 4 = ws.flatMap leBytes :=
        List.drop_left (l₁ := leBytes w) (l₂ := ws.flatMap leBytes)
      rw [List.drop_succ_cons, ih ws, List.flatMap_cons, Nat.mul_succ,
          Nat.add_comm (4 * n) 4, ← List.drop_drop (j := 4), step]

private theorem word_byte (ws : List (BitVec 32)) (i : Nat) :
    ((ws.drop (i / 4)).flatMap leBytes)[i % 4]? = (ws.flatMap leBytes)[i]? := by
  rw [drop_words, List.getElem?_drop, Nat.div_add_mod]

private theorem byte_count (ws : List (BitVec 32)) :
    (ws.flatMap leBytes).length = ws.length * 4 := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [List.flatMap_cons, leBytes] at *
                     <;> omega

/-- Word-indexed lookup agrees with all four byte reads, even at unaligned offsets
and across the end of the mapped text. -/
theorem vdsoWord_bytes (off : Nat) : vdsoWord off =
  (match vdsoImage[off]?, vdsoImage[off + 1]?, vdsoImage[off + 2]?, vdsoImage[off + 3]? with
   | some b0, some b1, some b2, some b3 =>
    some (BitVec.ofNat 32
      (b0.toNat + 0x100 * b1.toNat + 0x10000 * b2.toNat + 0x1000000 * b3.toNat))
   | _, _, _, _ => none) := by
  simp only [vdsoWord, vdsoImage, word_byte]
  rfl

theorem vdsoSeqlockLoops_count : vdsoSeqlockLoops.length = 5 := by decide +kernel

/-- Every listed paired-load seqlock loop of the pinned vDSO has the shape the IsaWitness seqlock reader theorem
assumes: `LDR seq; DMB ISHLD; loads...; DMB ISHLD; LDR seq` (same location), with every memory
access between the barriers listed. Checked by the kernel over
`vdsoImage` using `vdsoWord`, which agrees with direct reads by `vdsoWord_bytes`. -/
theorem vdsoSeqlockLoops_ok : vdsoSeqlockLoops.all SeqlockLoop.ok = true := by
  decide +kernel

/-- Non-vacuity: the image is the full 8192-byte vDSO, so `vdsoWord` reads real bytes. -/
theorem vdsoImage_length : vdsoImage.length = 8192 := by
  unfold vdsoImage
  rw [byte_count]
  decide +kernel

end OSWitness.Linux
end
