/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mremap
/-!
# `mremap`: non-vacuity (A-F11). No `K` admits a successful mremap whose moved page reads a byte
other than the one the old page held.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem mremapRow_moves (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (j : Nat)
    (jo : j < pageRound (i.args 1).toNat) (jn : j < pageRound (i.args 2).toNat)
    (differs : space.content e.k' u' (a + BitVec.ofNat 64 j) ≠
      space.content i.k i.user (i.args 0 + BitVec.ofNat 64 j)) :
    ¬ mremapRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, -, rg, st, -, -, mv, -⟩ := hc
  exact differs (mv j jo jn).2

end OSWitness.Linux
end
