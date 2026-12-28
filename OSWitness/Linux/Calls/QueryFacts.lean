/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Query
/-!
# Query rows: non-vacuity (A-F11)

* A successful `uname` always names its buffer in `e.writes`.
* `clock_gettime` never changes `K`.
* `getrandom` never reports more bytes than requested.
* `getpid` never returns anything but the thread group id.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem unameRow_writes {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    {v : BitVec 64} (h : unameRow i (.done e u')) (ok : e.ret = .ok v) :
    e.writes = [⟨i.args 0, utsnameSize⟩] := by
  obtain ⟨e', u'', hd, -, -, -, -, hm⟩ := h
  cases hd
  rw [ok] at hm
  exact hm.2

theorem clockGettimeRow_keeps {i : CallInput LinuxK Nat} {e : CallEffect LinuxK}
    {u' : UserSide} (h : clockGettimeRow i (.done e u')) : e.k' = i.k := by
  obtain ⟨e', u'', hd, hk, -⟩ := h
  cases hd
  exact hk

theorem getrandomRow_not_over (i : CallInput LinuxK Nat) (e : CallEffect LinuxK)
    (u' : UserSide) (n : BitVec 64) (h : e.ret = .ok n) (over : (i.args 1).toNat < n.toNat) :
    ¬ getrandomRow i (.done e u') := by
  intro hr
  rcases hr with ⟨e', u'', hd, -, -, -, -, hm⟩ | ⟨key, hb⟩ | ⟨kind, _, hb⟩
  · cases hd
    rw [h] at hm
    have : n.toNat ≤ (i.args 1).toNat := hm
    omega
  · cases hb
  · cases hb

theorem getpidRow_ret {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    (h : getpidRow i (.done e u')) : e.ret = .ok (BitVec.ofNat 64 i.k.tgid) := by
  obtain ⟨u'', hd, -⟩ := h
  cases hd
  rfl

end OSWitness.Linux
end
