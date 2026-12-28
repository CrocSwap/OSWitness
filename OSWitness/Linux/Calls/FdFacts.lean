/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Sched
/-!
# Descriptor and scheduler rows: non-vacuity (A-F11)

* `dup` never returns a descriptor that was open.
* A successful `pipe2` always opens its read end.
* `lseek` never changes `K`.
* `sched_yield` never returns anything but 0.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem dupRow_fresh {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    {fd : BitVec 64} (h : dupRow i (.done e u')) (ok : e.ret = .ok fd) :
    i.k.fds fd.toNat = none := by
  obtain ⟨⟨e', u'', hd, -, -, hm⟩, -⟩ := h
  cases hd
  rw [ok] at hm
  exact hm.1.1.2.1

theorem pipe2Row_opens {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    {v : BitVec 64} (h : pipe2Row i (.done e u')) (ok : e.ret = .ok v) :
    ∃ rd, i.k.fds rd = none ∧ e.k'.fds rd ≠ none := by
  obtain ⟨e', u'', hd, -, -, -, hm⟩ := h
  cases hd
  rw [ok] at hm
  obtain ⟨-, -, rd, wr, o, hrd, hwr, -, hk⟩ := hm
  refine ⟨rd, hrd.2.1, ?_⟩
  have hne : wr ≠ rd := by
    intro heq
    have := hwr.2.1
    simp [heq, LinuxK.setFd] at this
  rw [hk]
  simp [LinuxK.setFd, Ne.symm hne]

theorem lseekRow_keeps {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    (h : lseekRow i (.done e u')) : e.k' = i.k := by
  rcases h with ⟨e', u'', hd, hk, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩
  · cases hd
    exact hk
  all_goals cases hd

theorem schedYieldRow_zero {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    (h : schedYieldRow i (.done e u')) : e.ret = .ok 0 := by
  obtain ⟨u'', hd, -⟩ := h
  cases hd
  rfl

end OSWitness.Linux
end
