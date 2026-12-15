/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
/-!
# `mmap`: non-vacuity (checklist G6). No `K` admits a successful mmap returning an address that
is not page-aligned.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem mmapRow_aligned (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (mis : a.toNat % pageSize ≠ 0) :
    ¬ mmapRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  exact mis hc.1

end OSWitness.Linux
end
