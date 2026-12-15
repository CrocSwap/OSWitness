/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.PrctlFacts
public import OSWitness.Linux.Exit
/-!
# Lane B2: positive witnesses and output-flag agreement (burn-3 B2 review)

Each `*_admits` theorem shows that a row admits the real outcome. For any final user state the
frame rule allows (X0 = return, memory changed only in the declared writes, mappings kept), the
row holds of the kernel's result. Negatives cannot catch an over-constrained row, and these can.
Rows on the signer's path:

* `write(fd, buf, count)` on an open, writable, non-discarding object returns `count` and
  appends the `count` bytes at `buf` (the signer's `write(1, sig, 64)` is `count = 64`).
* A short write of `0 < n ≤ count` bytes is admitted too (`writeRow_admits_short`).
* `read` on a readable descriptor returns any `n ≤ count` with the buffer written; EOF is `n = 0`.
* `close` of an open descriptor returns 0 and drops it.
* `openat` returns the lowest free descriptor, bound with the requested access.
* `clock_gettime` returns 0 with the timespec written; `getrandom` returns any `n ≤ count`.

F-B2-1: every call flagged as output in `unmodelledCalls`, and every modelled B2 call that may
append, is in `linuxOutputCalls`.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The frame rule from its three parts, with mappings kept. -/
theorem framed_of {e : CallEffect LinuxK} {u u' : UserSide}
    (hr : u'.regs = e.ret.regs u.regs) (hm : MemConfinedRes e.writes u.mem u'.mem)
    (hmap : u'.map = u.map) : e.Framed u u' := by
  refine ⟨hr, hm, fun va _ => ?_⟩
  rw [hmap]
  cases h : u.map va with
  | none => exact Or.inl rfl
  | some x => exact Or.inr (Or.inr ⟨x, x, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem writeRow_admits (i : CallInput LinuxK Nat) (d : FileDesc)
    (hfd : i.k.fds (fdArg (i.args 0)) = some d) (hw : d.writable = true)
    (hnd : i.k.discards d.obj = false) (bytes : List (BitVec 8))
    (hlen : bytes.length = (i.args 2).toNat)
    (hc : ∀ j (h : j < bytes.length),
      space.content i.k i.user (i.args 1 + BitVec.ofNat 64 j) = some bytes[j])
    (u' : UserSide) (hr : u'.regs = (Ret.ok (i.args 2)).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    writeRow i (.done ⟨.ok (i.args 2), [], [], { i.k with written := fun o =>
      (if o = d.obj then i.k.written o ++ bytes else i.k.written o) }⟩ u') := by
  refine Or.inl ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, d, hfd, hw, Nat.le_refl _, id, ?_⟩
  simp only [hnd, Bool.false_eq_true, ↓reduceIte]
  exact ⟨bytes, hlen, hc, rfl⟩

/-- A short write: `n` bytes accepted (`0 < n ≤ count`) and those `n` bytes appended. The signer
loops on short writes. -/
theorem writeRow_admits_short (i : CallInput LinuxK Nat) (d : FileDesc)
    (hfd : i.k.fds (fdArg (i.args 0)) = some d) (hw : d.writable = true)
    (hnd : i.k.discards d.obj = false) (n : BitVec 64) (hpos : 0 < n.toNat)
    (hn : n.toNat ≤ (i.args 2).toNat) (bytes : List (BitVec 8)) (hlen : bytes.length = n.toNat)
    (hc : ∀ j (h : j < bytes.length),
      space.content i.k i.user (i.args 1 + BitVec.ofNat 64 j) = some bytes[j])
    (u' : UserSide) (hr : u'.regs = (Ret.ok n).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    writeRow i (.done ⟨.ok n, [], [], { i.k with written := fun o =>
      (if o = d.obj then i.k.written o ++ bytes else i.k.written o) }⟩ u') := by
  refine Or.inl ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, d, hfd, hw, hn, fun _ => hpos, ?_⟩
  simp only [hnd, Bool.false_eq_true, ↓reduceIte]
  exact ⟨bytes, hlen, hc, rfl⟩

theorem readRow_admits (i : CallInput LinuxK Nat) (d : FileDesc)
    (hfd : i.k.fds (fdArg (i.args 0)) = some d) (hrd : d.readable = true) (n : BitVec 64)
    (hn : n.toNat ≤ (i.args 2).toNat) (u' : UserSide) (hr : u'.regs = (Ret.ok n).regs i.user.regs)
    (hm : MemConfinedRes [⟨i.args 1, (i.args 2).toNat⟩] i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    readRow i (.done ⟨.ok n, [⟨i.args 1, (i.args 2).toNat⟩], [], i.k⟩ u') :=
  Or.inl ⟨⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, fun _ hb => List.mem_singleton.mp hb, hn⟩,
    fun _ _ _ _ _ => ⟨d, hfd, hrd⟩⟩

theorem closeRow_admits (i : CallInput LinuxK Nat)
    (hfd : (i.k.fds (fdArg (i.args 0))).isSome = true) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs) (hm : MemConfinedRes [] i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    closeRow i (.done ⟨.ok 0, [], [], i.k.dropFd (fdArg (i.args 0))⟩ u') :=
  ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, rfl, hfd, rfl⟩

theorem openatRow_admits (i : CallInput LinuxK Nat) (j o : Nat) (hj : i.k.fds j = none)
    (hlow : ∀ m, m < j → i.k.fds m ≠ none) (hj64 : j < 2 ^ 64) (u' : UserSide)
    (hr : u'.regs = (Ret.ok (BitVec.ofNat 64 j)).regs i.user.regs)
    (hm : MemConfinedRes [] i.user.mem u'.mem) (hmap : u'.map = i.user.map) :
    openatRow i (.done ⟨.ok (BitVec.ofNat 64 j), [], [], i.k.setFd j
      ⟨o, openReadable (openFlags i.args), openWritable (openFlags i.args)⟩⟩ u') := by
  have hj' : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hj64
  refine Or.inl ⟨⟨_, u', rfl, rfl, framed_of hr hm hmap,
    ⟨by rw [hj']; exact hj, by rw [hj']; exact hlow, _, rfl, rfl, by rw [hj']⟩, rfl⟩, ?_⟩
  · intro e u'' n h hret
    cases h
    cases hret

theorem clockGettimeRow_admits (i : CallInput LinuxK Nat) (u' : UserSide)
    (hr : u'.regs = (Ret.ok 0).regs i.user.regs)
    (hm : MemConfinedRes (clockGettimeWrites i.args) i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    clockGettimeRow i (.done ⟨.ok 0, clockGettimeWrites i.args, [], i.k⟩ u') :=
  ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, fun _ hb => hb, rfl, rfl⟩

theorem getrandomRow_admits (i : CallInput LinuxK Nat) (n : BitVec 64)
    (hn : n.toNat ≤ (i.args 1).toNat) (u' : UserSide) (hr : u'.regs = (Ret.ok n).regs i.user.regs)
    (hm : MemConfinedRes [⟨i.args 0, (i.args 1).toNat⟩] i.user.mem u'.mem)
    (hmap : u'.map = i.user.map) :
    getrandomRow i (.done ⟨.ok n, [⟨i.args 0, (i.args 1).toNat⟩], [], i.k⟩ u') :=
  Or.inl ⟨_, u', rfl, rfl, rfl, framed_of hr hm hmap, fun _ hb => List.mem_singleton.mp hb, hn⟩

/-! ## F-B2-1: output flags agree with `linuxOutputCalls` -/

/-- The modelled B2 calls whose rows may change `written`. -/
def b2OutputCalls : List Nat := [nrWrite, nrWritev]

theorem unmodelled_output_listed :
    ∀ c ∈ unmodelledCalls, c.output = true → c.nr ∈ linuxOutputCalls := by decide

theorem b2_output_listed : ∀ n ∈ b2OutputCalls, n ∈ linuxOutputCalls := by decide

end OSWitness.Linux
end
