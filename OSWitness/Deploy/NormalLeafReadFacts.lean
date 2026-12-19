/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NormalLeafRead

public section
namespace OSWitness.Deploy.NormalLeaf
open OSWitness.Machine IsaWitness.Std.Translate
open IsaWitness.Std (State)
set_option autoImplicit false
variable {h : RunHistory} {sel : Selection} {tid : Nat} {pos : RunPoint} {s : State} {x : VA}

theorem ReadAt.normal (ok : ReadAt s x) {c : Cfg} (cfg : cfgAt s x = some c)
    {level a : Nat} {d : BitVec 64} {t : TablePerms}
    (leaf : (translate c (memOf s) ⟨false, true, false, true⟩ x).leaf = some (level, a, d, t)) :
    (c.attrs ⟨false, true, false, true⟩ d.toNat).device = false := by
  obtain ⟨_, _, _, _, _, _, hc, hl, hd⟩ := ok
  rw [cfg] at hc
  cases hc
  rw [leaf] at hl
  cases hl
  exact hd

theorem Reads.selected (ok : Reads h sel) (pick : sel tid pos x) :
    ∃ state, h.atPoint tid pos = some state ∧ ReadAt state x := by
  obtain ⟨state, hs⟩ := Option.isSome_iff_exists.mp (ok.2.1 tid pos x pick)
  exact ⟨state, hs, ok.2.2.2 tid pos state hs x pick⟩

theorem Reads.nonempty (ok : Reads h sel) :
    ∃ t p a state, sel t p a ∧ h.atPoint t p = some state ∧ ReadAt state a := by
  obtain ⟨t, p, a, pick⟩ := ok.1
  obtain ⟨state, hs, good⟩ := ok.selected pick
  exact ⟨t, p, a, state, pick, hs, good⟩

/-- The caller must supply coverage of the entire readable domain to use
the stronger every-readable-address formulation at every recorded point. -/
theorem Reads.allReadable (ok : Reads h sel)
    (cover : ∀ t p state a, h.atPoint t p = some state →
      (el0ReadPA? state a).isSome = true → sel t p a) :
    h.Throughout fun _ _ state => ∀ a, (el0ReadPA? state a).isSome = true →
      ReadAt state a :=
  ⟨ok.2.2.1, fun t p state hs a ha => ok.2.2.2 t p state hs a (cover t p state a hs ha)⟩

theorem missing (pick : sel tid pos x) (absent : h.atPoint tid pos = none) : ¬ Reads h sel := by
  intro ok
  obtain ⟨_, hs, _⟩ := ok.selected pick
  rw [absent] at hs
  contradiction

theorem unreadable (pick : sel tid pos x) (atPos : h.atPoint tid pos = some s)
    (bad : el0ReadPA? s x = none) : ¬ Reads h sel := by
  intro ok
  have hs := (ok.2.2.2 tid pos s atPos x pick).1
  rw [bad] at hs
  contradiction

theorem device (pick : sel tid pos x) (atPos : h.atPoint tid pos = some s)
    {c : Cfg} (cfg : cfgAt s x = some c) {level a : Nat} {d : BitVec 64} {t : TablePerms}
    (leaf : (translate c (memOf s) ⟨false, true, false, true⟩ x).leaf = some (level, a, d, t))
    (dev : (c.attrs ⟨false, true, false, true⟩ d.toNat).device = true) : ¬ Reads h sel := by
  intro ok
  have normal := (ok.2.2.2 tid pos s atPos x pick).normal cfg leaf
  rw [dev] at normal
  contradiction

end OSWitness.Deploy.NormalLeaf
end
