/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
public import OSWitness.Contract.Effects
/-!
# `mmap`: non-vacuity (checklist G6). No `K` admits a successful mmap returning an address that
is not page-aligned, or a successful `MAP_FIXED_NOREPLACE` mmap over a recorded non-reserve page.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem mmapRow_aligned (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (mis : a.toNat % pageSize ≠ 0) :
    ¬ mmapRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  exact mis hc.1

/-- F4 non-vacuity: no `K` admits a successful `MAP_FIXED_NOREPLACE` mmap over a recorded page
that is not a stack reserve page (mm/mmap.c:411: such a call fails with `EEXIST`). -/
theorem mmapRow_noReplace_free (i : CallInput LinuxK Nat) (e : CallEffect LinuxK)
    (u' : UserSide) (a : BitVec 64) (h : e.ret = .ok a)
    (nr : (i.args 3).getLsbD mapFixedNoReplaceBit = true)
    (va : VA) (hit : (⟨i.args 0, pageRound (i.args 1).toNat⟩ : Buffer).Contains va)
    (rec : i.k.regions va ≠ none) (ns : ¬ i.k.stackReserve va) :
    ¬ mmapRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, hnr, -, -, free, -⟩ := hc
  have ha := hnr nr
  subst ha
  exact (free nr va (Buffer.containsT_of_contains hit)).elim rec ns

/-- Fixed test. An error number outside the list comes only from a fixed address in the last 4095 bytes. -/
theorem mmapRow_errno (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide) (n : Nat)
    (h : e.ret = .err n) (hm : mmapRow i (.done e u')) (other : n ∉ mmapErrnos) :
    2 ^ 64 - 4095 ≤ (i.args 0).toNat ∧ n = 2 ^ 64 - (i.args 0).toNat ∧ e.k' = i.k := by
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨num, -, hk, -⟩ := hc
  obtain ⟨-, top, eq⟩ := num.resolve_left other
  exact ⟨top, eq, hk⟩

/-- Page rounding gives a page multiple that covers the length (mm/mmap.c:369 PAGE_ALIGN). -/
theorem pageRound_aligned (n : Nat) : pageRound n % pageSize = 0 := by
  unfold pageRound
  exact Nat.mul_mod_left _ _

theorem le_pageRound (n : Nat) : n ≤ pageRound n := by
  unfold pageRound pageSize
  omega

end OSWitness.Linux
end
