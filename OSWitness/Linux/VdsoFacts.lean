/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Vdso
public import OSWitness.Linux.State
public import OSWitness.Contract.Laws
/-!
# C5 for Linux: `KernelRegionsVvar` (for every state), the pinned image, seqlock negatives
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- Stated by `simp` (unfolding `provided` by `rfl` recurses through the pinned image). -/
theorem provided_kernelRegions (vvar : VA) : (provided vvar).kernelRegions = vvarBytes := by
  simp only [provided]

theorem inBuffers_vvarBytes (k : LinuxK) (va : VA) : InBuffers (vvarBytes k) va ↔ VvarByte k va := by
  constructor
  · rintro ⟨b, hb, i, hi, rfl⟩
    simp only [vvarBytes, List.mem_filterMap, List.mem_range] at hb
    obtain ⟨n, _, hn⟩ := hb
    split at hn
    · cases hn
      have : i = 0 := by simp at hi; omega
      subst this; simpa using ‹VvarByte k _›
    · cases hn
  · intro h
    refine ⟨⟨va, 1⟩, ?_, 0, Nat.one_pos, by simp⟩
    simp only [vvarBytes, List.mem_filterMap, List.mem_range]
    refine ⟨va.toNat, va.isLt, ?_⟩
    simp [h]

/-- E-2 (A-F2a), per state: the kernel-updated regions of `provided vvar` are exactly the vvar- and
kernel-written-backed read-only regions of `Linux.space`, at every `k` (F-B3-1 closed on the instance
side: no invariant needed). -/
theorem kernelRegionsVvar_at (vvar : VA) (k : LinuxK) (va : VA) :
    InBuffers ((provided vvar).kernelRegions k) va ↔
      ∃ r, space.region k va = some r ∧ (r.backing = .vvar ∨ ∃ n, r.backing = .kernelWritten n) ∧
        r.perms.write = false := by
  rw [provided_kernelRegions]; exact inBuffers_vvarBytes k va

/-- At an exec-time state (`VvarMapped`), those bytes are exactly the vvar range, under every top byte. -/
theorem vvarBytes_of_mapped {vvar : VA} {k : LinuxK} (h : VvarMapped vvar k) (va : VA) :
    InBuffers ((provided vvar).kernelRegions k) va ↔ InBuffersT [⟨vvar, vvarLen⟩] va := by
  rw [provided_kernelRegions]; exact (inBuffers_vvarBytes k va).trans (h va)

/-- E-2 (A-F2a), the spine law: a Linux contract with `provided vvar` discharges `KernelRegionsVvar`
for any `inv`. -/
theorem kernelRegionsVvar {O : OSContract} {vvar : VA} (hK : O.K = LinuxK)
    (hs : HEq O.space space) (hp : HEq O.provided (provided vvar)) : O.KernelRegionsVvar := by
  cases O
  simp only at hK hs hp ⊢
  subst hK
  cases hs; cases hp
  intro k _ va
  exact kernelRegionsVvar_at vvar k va

private theorem off_eq {vvar : VA} {a b : Nat} (ha : a < 2 ^ 56) (hb : b < 2 ^ 56)
    (h : TagAlias (vvar + BitVec.ofNat 64 a) (vvar + BitVec.ofNat 64 b)) : a = b := by
  unfold TagAlias at h
  have ha' : a < 2 ^ 64 := by omega
  have hb' : b < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h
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
    refine (off_eq ?_ ?_ eq).symm <;> simp [pageBytes, vvarLen, vvarPages] at hi wl ⊢ <;> omega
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
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · left; simp [h, hs]
  · right; rw [h, hs]

end OSWitness.Linux
end
