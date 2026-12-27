/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Write
public import OSWitness.Linux.Calls.Read
public import OSWitness.Linux.Calls.Close
public import OSWitness.Linux.Calls.Openat
public import OSWitness.Linux.Calls.Fstat
/-!
# Lane B2 rows: non-vacuity (A-F11, checklist G6)

Each theorem names a user-visible outcome that no `K` admits:
* `read` never reports more bytes than `count`;
* a successful `close` never leaves the descriptor open;
* `openat` never returns a descriptor that was already open;
* `fstat` never changes `K`;
* a write to a `discards` object never appends output (F2).
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem readRow_not_over (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (n : BitVec 64) (h : e.ret = .ok n) (over : (i.args 2).toNat < n.toNat) :
    ¬ readRow i (.done e u') := by
  intro hr
  rcases hr with ⟨e₀, u₀, k', hr, -, he⟩ | ⟨hn, -⟩
  case inr => exact hn e u' rfl
  cases he
  rcases hr with ⟨⟨e', u'', hd, -, -, -, -, hm⟩, -⟩ | ⟨key, hb⟩ | ⟨kind, _, hb⟩
  · cases hd
    rw [h] at hm
    have : n.toNat ≤ (i.args 2).toNat := hm
    omega
  · cases hb
  · cases hb

theorem closeRow_released {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    {v : BitVec 64} (h : closeRow i (.done e u')) (ok : e.ret = .ok v) :
    e.k'.fds (fdArg (i.args 0)) = none := by
  rcases h with ⟨e₀, u₀, k', h, hs, he⟩ | ⟨hn, -⟩
  case inr => exact absurd rfl (hn e u')
  cases he
  obtain ⟨σ, rfl⟩ : ∃ σ, k' = withSig e₀.k' σ := sent_sig (n := 0) (Or.inl rfl) hs
  obtain ⟨e', u'', hd, -, -, -, hm⟩ := h
  cases hd
  rw [ok] at hm
  obtain ⟨-, -, hk⟩ := hm
  show e₀.k'.fds _ = none
  rw [hk]
  simp [LinuxK.dropFd]

theorem openatRow_fresh {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    {fd : BitVec 64} (h : openatRow i (.done e u')) (ok : e.ret = .ok fd) :
    i.k.fds fd.toNat = none := by
  rcases h with ⟨e₀, u₀, k', h, -, he⟩ | ⟨hn, -⟩
  case inr => exact absurd rfl (hn e u')
  cases he
  rcases h with ⟨⟨e', u'', hd, -, -, hm⟩, -⟩ | ⟨key, hb⟩ | ⟨kind, _, hb⟩
  · cases hd
    rw [ok] at hm
    exact hm.1.1
  · cases hb
  · cases hb

theorem fstatRow_keeps {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    (h : fstatRow i (.done e u')) : e.k' = i.k := by
  obtain ⟨e', u'', hd, hk, -⟩ := h
  cases hd
  exact hk

theorem writeRow_discards_keeps {i : CallInput LinuxK Nat} {e : CallEffect LinuxK}
    {u' : UserSide} {n : BitVec 64} (h : writeRow i (.done e u')) (ok : e.ret = .ok n)
    (dis : ∀ d, i.k.fds (fdArg (i.args 0)) = some d → i.k.discards d.obj = true) :
    e.k' = i.k := by
  rcases h with ⟨e', u'', hd, -, -, -, hm⟩ | ⟨key, hb⟩ | ⟨kind, _, hb⟩
  · cases hd
    rw [ok] at hm
    obtain ⟨d, hfd, -, -, -, hm⟩ := hm
    simp only [dis d hfd, ↓reduceIte] at hm
    exact hm.2
  · cases hb
  · cases hb

end OSWitness.Linux
end
