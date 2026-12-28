/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Futex
/-!
# `futex`: non-vacuity (A-F11). No `K` admits a `FUTEX_WAIT` that blocks while the word differs
from `val`, nor an undispatched untimed command returning an error other than ENOSYS.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem futexRow_wait_word (i : CallInput LinuxK Nat) (hd : futexDispatched i.args)
    (hc : futexCmd i.args = 0)
    (ne : readLE (space.content i.k i.user) (i.args 0) 4 ≠ some ((i.args 2).toNat % 2 ^ 32)) :
    ¬ futexRow i (.block (i.args 0)) := by
  intro h
  unfold futexRow at h
  dsimp only at h
  rw [if_neg (fun h0 => h0 hd), if_pos (Or.inl hc)] at h
  rcases h with ⟨-, hw⟩ | ⟨kind, _, hk⟩ | ⟨e, u', hk, -⟩
  · exact ne hw
  · cases hk
  · cases hk

theorem futexRow_unknown (i : CallInput LinuxK Nat) (hu : ¬ futexDispatched i.args)
    (e : CallEffect LinuxK) (u' : UserSide) (n : Nat) (hr : e.ret = .err n) (ne : n ≠ ENOSYS)
    (untimed : ¬ futexTimed i.args) :
    ¬ futexRow i (.done e u') := by
  intro h
  unfold futexRow at h
  dsimp only at h
  rw [if_pos hu] at h
  obtain ⟨e', u'', hk, -, hret⟩ := h
  cases hk
  rcases hret with hret | ⟨ht, -⟩
  · rw [hr] at hret
    cases hret
    exact ne rfl
  · exact untimed ht

/-- F7: the private flag does not change the command (`FUTEX_WAIT_PRIVATE` 128 is `FUTEX_WAIT`). -/
theorem futexCmd_private (args : Fin 6 → BitVec 64) (h : args 1 = 128#64) : futexCmd args = 0 := by
  unfold futexCmd; rw [h]; decide

end OSWitness.Linux
end
