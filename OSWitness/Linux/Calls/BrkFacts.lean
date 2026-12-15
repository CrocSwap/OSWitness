/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Brk
/-!
# `brk`: non-vacuity (A-F11). No `K` admits brk returning an errno other than EINTR, nor a
result that is neither the requested nor the old break.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem brkRow_errno (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (n : Nat) (h : e.ret = .err n) (ne : n ≠ EINTR) :
    ¬ brkRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  exact ne hc.1

theorem brkRow_result (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (v : BitVec 64) (h : e.ret = .ok v) (n1 : v ≠ BitVec.ofNat 64 i.k.brk) (n2 : v ≠ i.args 0) :
    ¬ brkRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  rcases hc with ⟨hv, -⟩ | ⟨hv, -⟩
  · exact n1 hv
  · exact n2 hv

end OSWitness.Linux
end
