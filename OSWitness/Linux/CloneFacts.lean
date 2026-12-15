/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Clone
/-!
# `clone`: non-vacuity (A-F11). No `K` admits a successful clone that returns the id of an
existing thread, or one that writes outside `parent_tid`.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem cloneRow_fresh (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (v : BitVec 64) (h : e.ret = .ok v) (old : v.toNat ∈ i.k.threads) :
    ¬ cloneRow i (.done e u') := by
  intro hc
  rcases hc with ⟨_, hr⟩ | ⟨e', u'', hr, -, -, hm⟩
  · cases hr
  · cases hr
    rw [h] at hm
    exact hm.2.1 old

theorem cloneRow_writes (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (b : Buffer) (hb : b ∈ e.writes) (other : b ≠ ⟨i.args 2, 4⟩) :
    ¬ cloneRow i (.done e u') := by
  intro hc
  rcases hc with ⟨_, hr⟩ | ⟨e', u'', hr, -, -, hm⟩
  · cases hr
  · cases hr
    generalize hret : e.ret = ret at hm
    cases ret with
    | ok v => exact other (List.mem_singleton.mp (hm.2.2.1 b hb))
    | err n => exact other (List.mem_singleton.mp (hm.2.1 b hb))

end OSWitness.Linux
end
