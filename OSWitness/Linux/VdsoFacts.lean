/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Vdso
public import OSWitness.Linux.State
public import OSWitness.Contract.Laws
/-!
# C5 for Linux: `KernelRegionsVvar` under `VvarMapped`, the pinned image, seqlock negatives
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- E-2 (A-F2a): with the vvar pages mapped as `VvarMapped` says in every state, a contract with
`Linux.space` and `provided vvar` satisfies `KernelRegionsVvar`. -/
theorem kernelRegionsVvar {O : OSContract} {vvar : VA} (hK : O.K = LinuxK)
    (hs : HEq O.space space) (hp : HEq O.provided (provided vvar))
    (inv : ∀ k, VvarMapped vvar k) : O.KernelRegionsVvar := by
  obtain ⟨K, Tid, launch, resumeInv, sp, calls, faults, signals, provided', threads, exits⟩ := O
  simp only at hK hs hp
  subst hK
  cases hs; cases hp
  intro k va
  exact (inv k va).symm

private theorem off_eq {vvar : VA} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : vvar + BitVec.ofNat 64 a = vvar + BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  have hv := vvar.isLt
  omega

/-- The time-namespace page never changes: a process outside a time namespace never sees it written. -/
theorem timens_page_fixed {vvar : VA} {u u' : UserSide} (h : vvarWordStep vvar u u')
    {i : Nat} (hi : i < pageBytes) :
    u'.mem (vvar + BitVec.ofNat 64 (pageBytes + i)) = u.mem (vvar + BitVec.ofNat 64 (pageBytes + i)) := by
  obtain ⟨w, wa, wl, conf, rule⟩ := h
  apply Classical.byContradiction
  intro ne
  obtain ⟨j, hj, eq⟩ := conf _ ne
  have hw : pageBytes + i = w + j := by
    refine off_eq ?_ ?_ eq <;> simp [pageBytes, vvarLen, vvarPages] at hi wl ⊢ <;> omega
  have lo : pageBytes ≤ w := by simp [pageBytes] at hw hi ⊢; omega
  have hi2 : w < 2 * pageBytes := by simp [pageBytes] at hw hi ⊢; omega
  have nrec : ¬ w < timeRecsEnd := by simp [timeRecsEnd, clockRecs, clockRecBytes, pageBytes] at lo ⊢; omega
  have npg : ¬ w < pageBytes := by omega
  simp [wordRule, nrec, npg, hi2] at rule

/-- A step that writes a non-leading word of a clock record needs that record's `seq` odd: a
reader that sees the same even `seq` before and after its reads saw no such write. -/
theorem data_needs_odd_seq {vvar : VA} {w : Nat} {u u' : UserSide} (h : wordRule vvar w u u')
    (rec : w < timeRecsEnd) (lead : w % clockRecBytes ≠ 0) :
    SeqOdd u.mem (vvar + BitVec.ofNat 64 (w / clockRecBytes * clockRecBytes)) := by
  simpa [wordRule, rec, lead] using h

/-- A seqlock step never decrements nor skips `seq`. -/
theorem seq_step {vvar : VA} {w : Nat} {u u' : UserSide} (h : wordRule vvar w u u')
    (rec : w < timeRecsEnd) (lead : w % clockRecBytes = 0) {s : Nat}
    (hs : readLE u.mem (vvar + BitVec.ofNat 64 w) 4 = some s) :
    readLE u'.mem (vvar + BitVec.ofNat 64 w) 4 = some ((s + 1) % 2 ^ 32) ∨
      readLE u'.mem (vvar + BitVec.ofNat 64 w) 4 = some s := by
  have hw : w / clockRecBytes * clockRecBytes = w := by
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero lead)
  simp only [wordRule, rec, lead, ite_true, hw] at h
  rcases h with h | ⟨h, _⟩
  · left; simp [h, hs]
  · right; rw [h, hs]

end OSWitness.Linux
end
