/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Write
/-!
# `write`: non-vacuity (checklist G6). No `K` admits a completed write that reports more bytes
than `count`.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem writeRow_not_over (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (n : BitVec 64) (h : e.ret = .ok n) (over : (i.args 2).toNat < n.toNat) :
    ¬ writeRow i (.done e u') := by
  intro hw
  rcases hw with ⟨e', u'', hr, -, -, -, hm⟩ | ⟨key, hb⟩ | ⟨kind, _, hb⟩
  · cases hr
    rw [h] at hm
    obtain ⟨d, -, -, hle, -⟩ := hm
    omega
  · cases hb
  · cases hb

end OSWitness.Linux
end
