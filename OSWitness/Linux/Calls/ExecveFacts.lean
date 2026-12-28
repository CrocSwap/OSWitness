/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Execve
/-!
# `execve`: what the rule says and that it can be met

* `execve_replaced`: with success the record names exactly the path, the arguments and the environment in memory, if the
  program has one thread.
* `execve_admits`: whatever stands in memory, the rule allows that the call succeeds. For this, a place in memory can hold
  one text only (`text_unique`) and one list only (`texts_unique`).
* `execve_error`: a call that comes back has failed, declared no writes, and kept `K` except that `SIGIO` may be
  pending.
* Fixed tests: `execve_sigio` (such a failure is allowed), `execve_waits` (the call may wait), and `execve_memory` (a call
  that comes back with a changed byte is not allowed).
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- Two lists without `z` that are read from the same places up to the first `z` are equal. -/
private theorem ended_unique {α : Type} {z : α} {R : Nat → α → Prop} (one : ∀ i x y, R i x → R i y → x = y)
    {xs ys : List α} (hx : ∀ x ∈ xs, x ≠ z) (hy : ∀ y ∈ ys, y ≠ z)
    (rx : ∀ i (h : i < (xs ++ [z]).length), R i (xs ++ [z])[i]) (ry : ∀ i (h : i < (ys ++ [z]).length), R i (ys ++ [z])[i]) :
    xs = ys := by
  have short : ∀ {as bs : List α}, (∀ b ∈ bs, b ≠ z) → (∀ i (h : i < (as ++ [z]).length), R i (as ++ [z])[i]) →
      (∀ i (h : i < (bs ++ [z]).length), R i (bs ++ [z])[i]) → bs.length ≤ as.length := by
    intro as bs hb ra rb
    refine Nat.le_of_not_lt fun lt => ?_
    have a := ra as.length (by simp)
    have b := rb as.length (by simp; omega)
    rw [List.getElem_append_left lt] at b
    simp only [List.getElem_concat_length] at a
    exact hb _ (List.getElem_mem lt) (one _ _ _ b a)
  refine List.ext_getElem (Nat.le_antisymm (short hx ry rx) (short hy rx ry)) fun i h h' => ?_
  have a := rx i (by simp; omega)
  have b := ry i (by simp; omega)
  rw [List.getElem_append_left h] at a
  rw [List.getElem_append_left h'] at b
  exact one _ _ _ a b

variable {M : Exec.Bytes} {a : VA}

theorem text_unique {t t' : List (BitVec 8)} (h : Exec.TextAt M a t) (h' : Exec.TextAt M a t') : t = t' :=
  ended_unique (R := fun i b => M (a + BitVec.ofNat 64 i) = some b)
    (fun _ _ _ x y => Option.some.inj (x.symm.trans y)) h.1 h'.1 h.2 h'.2

theorem word_unique {w w' : BitVec 64} (h : Exec.WordAt M a w) (h' : Exec.WordAt M a w') : w = w' := by
  refine BitVec.eq_of_getLsbD_eq fun j lt => ?_
  have same := Option.some.inj ((h (j / 8) (by omega)).symm.trans (h' (j / 8) (by omega)))
  have bit := congrArg (fun b => b.getLsbD (j % 8)) same
  simp only [BitVec.getLsbD_extractLsb'] at bit
  have pos : 8 * (j / 8) + j % 8 = j := Nat.div_add_mod j 8
  have low : j % 8 < 8 := Nat.mod_lt _ (by decide)
  simpa [pos, low] using bit

theorem texts_unique {ts ts' : List (List (BitVec 8))} (h : TextsAt M a ts) (h' : TextsAt M a ts') : ts = ts' := by
  rcases h with ⟨z, rfl⟩ | ⟨nz, ps, len, np, words, texts⟩ <;> rcases h' with ⟨z', rfl⟩ | ⟨nz', ps', len', np', words', texts'⟩
  · rfl
  · exact absurd z nz'
  · exact absurd z' nz
  · have same : ps = ps' := ended_unique (R := fun i w => Exec.WordAt M (a + BitVec.ofNat 64 (8 * i)) w)
      (fun _ _ _ => word_unique) np np' words words'
    subst same
    exact List.ext_getElem (len.symm.trans len') fun j h h' =>
      text_unique (texts j (len ▸ h) h) (texts' j (len ▸ h) h')

variable {i : CallInput LinuxK Nat}

/-- With success and one thread the record names exactly what stands in memory at the call. -/
theorem execve_replaced {path path' : List (BitVec 8)} {argv envp argv' envp' : List (List (BitVec 8))}
    (h : execveRow i (.terminal (.replaced path argv envp))) (one : i.k.threads = [i.tid])
    (hp : Exec.TextAt (space.content i.k i.user) (i.args 0) path')
    (ha : TextsAt (space.content i.k i.user) (i.args 1) argv') (he : TextsAt (space.content i.k i.user) (i.args 2) envp') :
    path = path' ∧ argv = argv' ∧ envp = envp' := by
  rcases h with ⟨_, _, _, -, -, hd⟩ | ⟨-, h⟩
  · cases hd
  rcases h with ⟨_, _, _, hd, asked⟩ | ⟨_, _, hd, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩ | hd
  · cases hd; exact ⟨(asked one).1 _ hp, (asked one).2.1 _ ha, (asked one).2.2 _ he⟩
  all_goals cases hd

/-- Whatever stands in memory, the call may succeed. -/
theorem execve_admits (i : CallInput LinuxK Nat) : ∃ path argv envp, execveRow i (.terminal (.replaced path argv envp)) := by
  classical
  have text : ∃ p, ∀ t, Exec.TextAt (space.content i.k i.user) (i.args 0) t → p = t := by
    by_cases h : ∃ t, Exec.TextAt (space.content i.k i.user) (i.args 0) t
    · exact ⟨h.choose, fun _ h' => text_unique h.choose_spec h'⟩
    · exact ⟨[], fun t h' => absurd ⟨t, h'⟩ h⟩
  have list : ∀ a, ∃ l, ∀ ts, TextsAt (space.content i.k i.user) a ts → l = ts := fun a => by
    by_cases h : ∃ ts, TextsAt (space.content i.k i.user) a ts
    · exact ⟨h.choose, fun _ h' => texts_unique h.choose_spec h'⟩
    · exact ⟨[], fun ts h' => absurd ⟨ts, h'⟩ h⟩
  obtain ⟨p, hp⟩ := text
  obtain ⟨a, ha⟩ := list (i.args 1)
  obtain ⟨e, he⟩ := list (i.args 2)
  exact ⟨p, a, e, .inr ⟨fun _ _ h => (nomatch h), .inl ⟨p, a, e, rfl, fun _ => ⟨hp, ha, he⟩⟩⟩⟩

/-- A call that comes back has failed and has changed nothing in the record, except that `SIGIO` may be pending. -/
theorem execve_error {e : CallEffect LinuxK} {u' : UserSide} (h : execveRow i (.done e u')) :
    (∃ n, e.ret = .err n) ∧ (∃ k₁, SentThr i.k k₁ i.tid 29 ∧ SentProc k₁ e.k' 29) ∧ e.writes = [] := by
  rcases h with ⟨_, _, _, h, hR, hd⟩ | ⟨hn, -⟩
  · cases hd
    rcases h with ⟨_, _, _, hd, -⟩ | ⟨_, _, hd, hk, -, -, hw, hr⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩ | hd
    · cases hd
    · cases hd
      obtain ⟨k₁, h₁, h₂⟩ := hR
      exact ⟨hr, ⟨k₁, hk ▸ h₁, h₂⟩, hw⟩
    all_goals cases hd
  · exact absurd rfl (hn e u')

/-- Fixed test: the call may fail with `ENOEXEC` (8) and leave `SIGIO` pending in its caller. -/
theorem execve_sigio (i : CallInput LinuxK Nat) : ∃ e u', execveRow i (.done e u') ∧ e.ret = .err 8 ∧
    e.k'.sig.pending i.tid = i.k.sig.pending i.tid ||| sigBit 29 := by
  let k' := withSig i.k { i.k.sig with
    pending := fun t => if t = i.tid then i.k.sig.pending t ||| sigBit 29 else i.k.sig.pending t }
  let u' : UserSide := ⟨(Ret.err 8).regs i.user.regs, i.user.map, i.user.mem⟩
  refine ⟨⟨.err 8, [], [], k', none⟩, u', .inl ⟨⟨.err 8, [], [], i.k, none⟩, u', k', .inr (.inl ⟨_, _, rfl, rfl, rfl, ?_, rfl, 8, rfl⟩),
    ⟨k', .inr rfl, .inl rfl⟩, rfl⟩, rfl, by simp [k', withSig]⟩
  refine ⟨rfl, rfl, fun va _ => .inl rfl, fun va _ => ?_⟩
  cases h : i.user.map va with
  | none => exact .inl rfl
  | some m => exact .inr (.inr ⟨m, m, rfl, rfl, rfl, rfl, rfl, rfl⟩)

/-- Fixed test: the call may wait. -/
theorem execve_waits (i : CallInput LinuxK Nat) (key : BitVec 64) : execveRow i (.block key) :=
  .inr ⟨fun _ _ h => (nomatch h), .inr (.inr (.inl ⟨key, rfl⟩))⟩

/-- Fixed test: a call that comes back with another byte in memory is not allowed. -/
theorem execve_memory {e : CallEffect LinuxK} {u' : UserSide} {va : VA} {b b' : BitVec 8}
    (was : i.user.mem va = some b) (now : u'.mem va = some b') (ne : b' ≠ b) : ¬ execveRow i (.done e u') := by
  rintro (⟨_, _, _, h, -, hd⟩ | ⟨hn, -⟩)
  · cases hd
    rcases h with ⟨_, _, _, hd, -⟩ | ⟨_, _, hd, -, -, hf, hw, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩ | hd
    · cases hd
    · cases hd
      rcases hf.2.2.1 va (by rw [hw]; simp [InBuffersT, InBuffers]) with h | h | h
      · exact ne (Option.some.inj (now.symm.trans (h.trans was)))
      · cases was.symm.trans h
      · cases now.symm.trans h
    all_goals cases hd
  · exact absurd rfl (hn e u')

end OSWitness.Linux
end
