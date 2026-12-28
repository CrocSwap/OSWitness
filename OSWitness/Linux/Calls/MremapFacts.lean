/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mremap
public import OSWitness.Contract.Effects
/-!
# `mremap`: non-vacuity (A-F11). No `K` admits a successful mremap whose moved page reads a byte
other than the one the old page held. It succeeds over a gap where Linux does, and moves nothing there.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- Fixed test: a recorded page arrives with its content. -/
theorem mremapRow_moves (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (j : Nat)
    (jo : j < pageRound (i.args 1).toNat % 2 ^ 64) (jn : j < pageRound (i.args 2).toNat)
    (there : i.k.regions (i.args 0 + BitVec.ofNat 64 j) ≠ none)
    (live : ¬ i.k.stackReserve (i.args 0 + BitVec.ofNat 64 j))
    (differs : space.content e.k' u' (a + BitVec.ofNat 64 j) ≠
      space.content i.k i.user (i.args 0 + BitVec.ofNat 64 j)) :
    ¬ mremapRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rg, st, sr, -, -, mv, -⟩ := hc
  exact differs ((mv j jo jn _ rfl).1 ⟨there, live⟩).2.2

/-- Fixed test: at a gap in the old range nothing arrives, and a free page below the stack counts as a gap. The page at
the new address keeps its region and content (measured on GB10). -/
theorem mremapRow_gap (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (hm : mremapRow i (.done e u')) (j : Nat)
    (jo : j < pageRound (i.args 1).toNat % 2 ^ 64) (jn : j < pageRound (i.args 2).toNat)
    (gap : i.k.regions (i.args 0 + BitVec.ofNat 64 j) = none ∨ i.k.stackReserve (i.args 0 + BitVec.ofNat 64 j)) :
    e.k'.regions (a + BitVec.ofNat 64 j) = i.k.regions (a + BitVec.ofNat 64 j) ∧
      space.content e.k' u' (a + BitVec.ofNat 64 j) = space.content i.k i.user (a + BitVec.ofNat 64 j) := by
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rg, st, sr, hk, -, mv, -⟩ := hc
  have g := (mv j jo jn _ rfl).2 fun m => gap.elim m.1 m.2
  exact ⟨(congrArg (fun k => k.regions (a + BitVec.ofNat 64 j)) hk).trans g.1, g.2.2⟩

/-- Fixed test: a page that arrives is no free page below the stack any more. -/
theorem mremapRow_arrives (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (hm : mremapRow i (.done e u')) (j : Nat)
    (jo : j < pageRound (i.args 1).toNat % 2 ^ 64) (jn : j < pageRound (i.args 2).toNat)
    (there : i.k.regions (i.args 0 + BitVec.ofNat 64 j) ≠ none)
    (live : ¬ i.k.stackReserve (i.args 0 + BitVec.ofNat 64 j)) : ¬ e.k'.stackReserve (a + BitVec.ofNat 64 j) := by
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rg, st, sr, hk, -, mv, -⟩ := hc
  rw [hk]
  exact ((mv j jo jn _ rfl).1 ⟨there, live⟩).2.1

/-- Fixed test: a call that shrinks or moves the old range leaves the free pages below the stack in it as they are, so the
stack can still grow there (measured on GB10). -/
theorem mremapRow_keeps_reserve (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (hm : mremapRow i (.done e u')) (va : VA)
    (old : (⟨i.args 0, pageRound (i.args 1).toNat % 2 ^ 64⟩ : Buffer).ContainsT va)
    (out : ¬ (⟨a, pageRound (i.args 2).toNat⟩ : Buffer).ContainsT va) (free : i.k.stackReserve va) :
    e.k'.regions va = i.k.regions va ∧ e.k'.stackReserve va := by
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rg, st, sr, hk, -, -, -, left⟩ := hc
  obtain ⟨s, keep, drop⟩ := left va old out
  rw [hk]
  refine ⟨?_, s.mpr free⟩
  cases d : (i.args 3).getLsbD 2 with
  | true => exact (keep d).1
  | false => exact ((drop d).2 free).1

/-- Fixed test: without `MREMAP_FIXED` no page that was mapped is overwritten, except in the old range. -/
theorem mremapRow_place_free (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (notFixed : (i.args 3).getLsbD 1 = false) (va : VA)
    (new : (⟨a, pageRound (i.args 2).toNat⟩ : Buffer).ContainsT va)
    (out : ¬ (⟨i.args 0, pageRound (i.args 1).toNat % 2 ^ 64⟩ : Buffer).ContainsT va)
    (there : i.k.regions va ≠ none) (live : ¬ i.k.stackReserve va) : ¬ mremapRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, free, -⟩ := hc
  exact (free notFixed va new out).elim there live

/-- Fixed test: without a mapping at the first page there is no success. -/
theorem mremapRow_first (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (some_len : 0 < pageRound (i.args 1).toNat % 2 ^ 64)
    (gap : i.k.regions (i.args 0) = none ∨ i.k.stackReserve (i.args 0)) : ¬ mremapRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, first, -⟩ := hc
  have m := first.1 some_len (i.args 0) ⟨_, ⟨0, show 0 < pageSize by decide, by simp⟩, rfl⟩
  exact gap.elim m.1 m.2

/-- Fixed test: after `MREMAP_DONTUNMAP` an anonymous page of the old range reads as zero. -/
theorem mremapRow_dontunmap_anon (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (hm : mremapRow i (.done e u'))
    (keep : (i.args 3).getLsbD 2 = true) (va : VA) (r : Region)
    (old : (⟨i.args 0, pageRound (i.args 1).toNat % 2 ^ 64⟩ : Buffer).ContainsT va)
    (out : ¬ (⟨a, pageRound (i.args 2).toNat⟩ : Buffer).ContainsT va)
    (hr : i.k.regions va = some r) (anon : r.backing = .anon) (live : ¬ i.k.stackReserve va) :
    space.content e.k' u' va = some 0#8 := by
  obtain ⟨e', u'', hd, -, -, hc⟩ := hm
  cases hd
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, rg, st, sr, -, -, -, -, left⟩ := hc
  exact ((left va old out).2.1 keep).2.1 r hr anon live

/-- Fixed test: two pages with flags 0 and equal lengths succeed when only the first page is recorded; nothing is asked
of the second (measured on GB10). `same`: the record is the same under every top byte. -/
theorem mremapRow_hole_admits (u : UserSide) (k : LinuxK) (tid : Nat) (args : Fin 6 → BitVec 64) (A : VA)
    (a0 : args 0 = A) (a1 : args 1 = 8192#64) (a2 : args 2 = 8192#64) (a3 : args 3 = 0#64)
    (hA : A.toNat % pageSize = 0) (low : A.toNat < 2 ^ 56)
    (first : ∀ va, (⟨A, pageSize⟩ : Buffer).ContainsT va → k.regions va ≠ none ∧ ¬ k.stackReserve va)
    (same : ∀ v w, TagAlias v w → k.regions w = k.regions v ∧ (k.stackReserve w ↔ k.stackReserve v) ∧
      space.content k u w = space.content k u v) :
    ∃ e u', mremapRow ⟨args, u, k, tid⟩ (.done e u') ∧ e.ret = .ok A := by
  have h1 : pageRound (8192#64).toNat = 8192 := by decide
  have h2 : 8192 % 2 ^ 64 = 8192 := by decide
  have f (n : Nat) : (0#64).getLsbD n = false := by simp
  refine ⟨⟨.ok A, [⟨A, 8192⟩, ⟨A, 8192⟩], [⟨A, 8192⟩, ⟨A, 8192⟩], k, none⟩, ⟨(Ret.ok A).regs u.regs, u.map, u.mem⟩,
    ⟨_, _, rfl, ⟨rfl, rfl, fun va _ => .inl rfl, fun va _ => ?_⟩, rfl, ?_⟩, rfl⟩
  · dsimp only
    cases h : u.map va with
    | none => exact .inl rfl
    | some m => exact .inr (.inr ⟨m, m, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · dsimp only
    simp only [a0, a1, a2, a3, h1, h2, f]
    refine ⟨hA, hA, by decide, fun _ => (Nat.mod_eq_of_lt low).symm, nofun, trivial,
      ⟨fun _ => first, fun h => ?_, nofun⟩, fun h => ?_, fun h => ?_, fun h => absurd h (by decide),
      fun _ va n o => absurd n o,
      k.regions, k.stored, k.stackReserve, rfl, fun _ _ _ => ⟨rfl, rfl, Iff.rfl⟩,
      fun j _ _ va t => ⟨fun m => ⟨(same _ _ t).1, fun s => m.2 ((same _ _ t).2.1.mp s), (same _ _ t).2.2⟩,
        fun _ => ⟨rfl, Iff.rfl, rfl⟩⟩,
      fun j lo hi => absurd hi (by omega), fun va o n => absurd o n⟩
    · rcases h with h | ⟨h, -⟩
      · exact absurd h (by decide)
      · cases h
    · rcases h with h | h
      · exact absurd h (by decide)
      · cases h
    · rcases h with h | h | h
      · exact absurd h (by decide)
      · cases h
      · cases h

/-- Fixed test: an old length of `2^64 - 1` counts as 0. With `MREMAP_MAYMOVE` on memory that isn't private anonymous the
call can succeed, and every page outside the new range stays as it was (measured on GB10). -/
theorem mremapRow_wrap_admits (u : UserSide) (k : LinuxK) (tid : Nat) (args : Fin 6 → BitVec 64) (A B : VA) (r0 : Region)
    (a0 : args 0 = A) (a1 : args 1 = 18446744073709551615#64) (a2 : args 2 = 4096#64) (a3 : args 3 = 1#64)
    (hA : A.toNat % pageSize = 0) (hB : B.toNat % pageSize = 0)
    (old : k.regions A = some r0) (kind : r0.backing ≠ .anon)
    (free : ∀ va, (⟨B, 4096⟩ : Buffer).ContainsT va → k.regions va = none ∨ k.stackReserve va) :
    ∃ e u', mremapRow ⟨args, u, k, tid⟩ (.done e u') ∧ e.ret = .ok B ∧
      ∀ va, ¬ (⟨B, 4096⟩ : Buffer).ContainsT va → e.k'.regions va = k.regions va := by
  classical
  have h1 : pageRound (18446744073709551615#64).toNat % 2 ^ 64 = 0 := by decide
  have h2 : pageRound (4096#64).toNat = 4096 := by decide
  have f0 : (1#64).getLsbD 0 = true := by decide
  have f1 : (1#64).getLsbD 1 = false := by decide
  have f2 : (1#64).getLsbD 2 = false := by decide
  have empty (va : VA) : ¬ (⟨A, 0⟩ : Buffer).ContainsT va := fun ⟨_, ⟨_, h, _⟩, _⟩ => Nat.not_lt_zero _ h
  let rg : VA → Option Region := fun va =>
    if (⟨B, 4096⟩ : Buffer).ContainsT va then some ⟨r0.perms, r0.backing⟩ else k.regions va
  let sr : VA → Prop := fun va => ¬ (⟨B, 4096⟩ : Buffer).ContainsT va ∧ k.stackReserve va
  refine ⟨⟨.ok B, [⟨A, 0⟩, ⟨B, 4096⟩], [⟨A, 0⟩, ⟨B, 4096⟩], { k with regions := rg, stackReserve := sr }, none⟩,
    ⟨(Ret.ok B).regs u.regs, u.map, u.mem⟩,
    ⟨_, _, rfl, ⟨rfl, rfl, fun va _ => .inl rfl, fun va _ => ?_⟩, rfl, ?_⟩, rfl, fun va n => if_neg n⟩
  · dsimp only
    cases h : u.map va with
    | none => exact .inl rfl
    | some m => exact .inr (.inr ⟨m, m, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · dsimp only
    simp only [a0, a1, a2, a3, h1, h2, f0, f1, f2]
    exact ⟨hB, hA, by decide, nofun, nofun, trivial,
      ⟨fun h => absurd h (by decide), fun _ va o => (empty va o).elim, nofun⟩,
      fun _ va _ o => (empty va o).elim, fun _ h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ va n _ => free va n, rg, k.stored, sr, rfl, fun va _ n => ⟨if_neg n, rfl, and_iff_right n⟩, fun j h => absurd h (Nat.not_lt_zero j),
      fun j _ hj va t => ⟨fun s => s.1 ⟨_, ⟨j, hj, rfl⟩, t⟩, r0, r0.backing, old, if_pos ⟨_, ⟨j, hj, rfl⟩, t⟩, fun h => absurd h kind⟩,
      fun va o => (empty va o).elim⟩

/-- sve-c (B3 vvar): no successful mremap grows a `[vvar]` mapping (EFAULT, mm/mremap.c:1740). -/
theorem mremapRow_vvar_grow (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a)
    (grow : pageRound (i.args 1).toNat % 2 ^ 64 < pageRound (i.args 2).toNat) (va : VA)
    (hit : (⟨i.args 0, pageRound (i.args 1).toNat % 2 ^ 64⟩ : Buffer).Contains va) (r : Region)
    (hr : i.k.regions va = some r) (hv : r.backing = .vvar) :
    ¬ mremapRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hd, -, -, hc⟩ := hm
  cases hd
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, -, hx, -⟩ := hc
  exact (hx (Or.inl grow) va r (Buffer.containsT_of_contains hit) hr).2.1 hv

/-- Without `MREMAP_MAYMOVE` the call returns the old address without its top byte: the same byte of
memory, and for an address without a tag the same address (mm/mremap.c:1984). -/
theorem mremapRow_inPlace (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (a : BitVec 64) (h : e.ret = .ok a) (stay : (i.args 3).getLsbD 0 = false)
    (hm : mremapRow i (.done e u')) :
    TagAlias a (i.args 0) ∧ ((i.args 0).toNat < 2 ^ 56 → a = i.args 0) := by
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, hs, -⟩ := hc
  have hs := hs stay
  refine ⟨?_, fun lt => BitVec.eq_of_toNat_eq ?_⟩
  · unfold TagAlias; omega
  · omega

end OSWitness.Linux
end
