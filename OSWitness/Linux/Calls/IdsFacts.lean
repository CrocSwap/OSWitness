/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Table
/-!
# User and group ids: numbers, and what a program that gives up its rights gets

* Each of the 17 numbers stands in one list only.
* `setresuid(x, x, x)` and `setresgid(x, x, x)` with `x ≠ -1`, if they succeed, leave no other id
  (`setresuid_drops`, `setresgid_drops`), and `setgroups(0, _)` leaves no further group (`setgroups_none`).
* `setuid(x)` alone is not enough: without the capability, the old saved id may stay (`setuid_may_keep_saved`).
* After an error, all ids are as before, so a program must look at the result (`setIds_error`). If the result is 0, the
  change was made (`setIds_zero`), unless a seccomp filter answers in place of the call.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

set_option maxRecDepth 8192 in
theorem id_numbers : (linuxRowList.map (·.1)).Nodup ∧ ∀ p ∈ idRowList,
    p.1 ∉ unmodelledCalls.map (·.nr) ∧ p.1 ∉ uncoveredCalls.map (·.nr) := by
  refine ⟨by decide, ?_⟩
  simp only [idRowList, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => nomatch h⟩ <;> decide

variable {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide} {v : BitVec 64} {c : Ids}

/-- After an error nothing has changed. -/
theorem setIds_error {R : CallInput LinuxK Nat → Ids → Ids → Prop} {n : Nat} (h : setIdsRow R i (.done e u'))
    (err : e.ret = .err n) : e.k' = i.k := by
  obtain ⟨e', u'', hd, -, -, -, hm⟩ := h
  cases hd; rw [err] at hm; exact hm.2

/-- If the program gets 0, the ids have changed by `R`: no error looks like 0. This is about the call itself. A seccomp
filter that answers 0 in place of the call changes no ids, and this row doesn't apply. -/
theorem setIds_zero {R : CallInput LinuxK Nat → Ids → Ids → Prop} (h : setIdsRow R i (.done e u'))
    (zero : e.ret.x0 = 0#64) : IdsChange i.k i.tid (R i) e.k' := by
  obtain ⟨e', u'', hd, -, -, -, hm⟩ := h
  cases hd
  cases hret : e.ret with
  | ok v => rw [hret] at hm; exact hm.2
  | err n =>
    rw [hret] at hm zero
    have range := List.mem_range'_1.mp hm.1
    have z : BitVec.ofNat 64 n = 0#64 := by simpa [Ret.x0] using zero
    have m := congrArg BitVec.toNat z
    simp only [BitVec.toNat_ofNat] at m
    omega

/-- After success the ids of the thread have changed by `R`, and those of the others are as before. -/
theorem setIds_ok {R : CallInput LinuxK Nat → Ids → Ids → Prop} (h : setIdsRow R i (.done e u')) (ok : e.ret = .ok v)
    (known : i.k.ids i.tid = some c) :
    (∃ c', e.k'.ids i.tid = some c' ∧ R i c c') ∧ ∀ t, t ≠ i.tid → e.k'.ids t = i.k.ids t := by
  obtain ⟨e', u'', hd, -, -, -, hm⟩ := h
  cases hd; rw [ok] at hm
  obtain ⟨-, d, new, hk, hc⟩ := hm
  rw [known] at hc
  obtain ⟨c', rfl, hR⟩ := hc
  exact ⟨⟨c', by rw [hk]; exact ite_eq_left rfl, hR⟩, fun t ne => by rw [hk]; exact ite_eq_right ne⟩

private theorem all_three {x : BitVec 32} {a b : IdSet} (real : x ≠ noId) (h : SetThree x x x a b) : b = ⟨x, x, x, x⟩ := by
  obtain ⟨hr, he, hs, hf⟩ := h
  rw [given, ite_eq_right real] at hr he hs
  have hf : b.fs = x := hf.elim (fun h => h.trans he) fun h => absurd h.1 real
  cases b
  simp only at hr he hs hf
  rw [hr, he, hs, hf]

/-- `setresuid(x, x, x)` with `x ≠ -1` and success: no other user id is left. -/
theorem setresuid_drops (h : setresuidRow i (.done e u')) (ok : e.ret = .ok v) (known : i.k.ids i.tid = some c)
    (real : idArg (i.args 0) ≠ noId) (h1 : idArg (i.args 1) = idArg (i.args 0)) (h2 : idArg (i.args 2) = idArg (i.args 0)) :
    ∃ c', e.k'.ids i.tid = some c' ∧ c'.group = c.group ∧ c'.groups = c.groups ∧
      c'.user = ⟨idArg (i.args 0), idArg (i.args 0), idArg (i.args 0), idArg (i.args 0)⟩ := by
  obtain ⟨⟨c', hc, hu, hg, hl⟩, -⟩ := setIds_ok h ok known
  rw [h1, h2] at hu
  exact ⟨c', hc, hg, hl, all_three real hu⟩

/-- `setresgid(x, x, x)` with `x ≠ -1` and success: no other group id is left, except the further groups. -/
theorem setresgid_drops (h : setresgidRow i (.done e u')) (ok : e.ret = .ok v) (known : i.k.ids i.tid = some c)
    (real : idArg (i.args 0) ≠ noId) (h1 : idArg (i.args 1) = idArg (i.args 0)) (h2 : idArg (i.args 2) = idArg (i.args 0)) :
    ∃ c', e.k'.ids i.tid = some c' ∧ c'.user = c.user ∧ c'.groups = c.groups ∧
      c'.group = ⟨idArg (i.args 0), idArg (i.args 0), idArg (i.args 0), idArg (i.args 0)⟩ := by
  obtain ⟨⟨c', hc, hu, hg, hl⟩, -⟩ := setIds_ok h ok known
  rw [h1, h2] at hu
  exact ⟨c', hc, hg, hl, all_three real hu⟩

/-- `setgroups(0, _)` with success: no further group is left. -/
theorem setgroups_none (h : setgroupsRow i (.done e u')) (ok : e.ret = .ok v) (known : i.k.ids i.tid = some c)
    (none : intArg (i.args 0) = 0) : ∃ c', e.k'.ids i.tid = some c' ∧ c'.user = c.user ∧ c'.group = c.group ∧
      c'.groups = [] := by
  obtain ⟨⟨c', hc, hu, hg, hl⟩, -⟩ := setIds_ok h ok known
  exact ⟨c', hc, hu, hg, List.Perm.eq_nil (hl [] ⟨none.symm, fun _ h => nomatch h⟩ (.inl rfl))⟩

/-- `getuid` gives the recorded id. -/
theorem getId_known {get : Ids → BitVec 32} (h : getIdRow get i (.done e u')) (known : i.k.ids i.tid = some c) :
    e.ret = .ok ((get c).setWidth 64) := by
  obtain ⟨e', u'', v, hd, -, -, -, -, hr, hv⟩ := h
  cases hd; rw [hr, hv c known]

/-- A program that runs as `x` and can go back to `y` still can after `setuid(x)` without the capability. -/
theorem setuid_may_keep_saved {x y : BitVec 32} (real : x ≠ noId) :
    SetOne x ⟨x, y, y, y⟩ ⟨x, x, y, x⟩ := ⟨real, .inr ⟨.inl rfl, rfl⟩⟩

end OSWitness.Linux
end
