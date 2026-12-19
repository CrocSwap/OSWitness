/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.NormalLeafExample

public section
namespace OSWitness.Standard.NormalLeaf
open OSWitness.Deploy OSWitness.Deploy.NormalLeaf OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Export.UserMappedPage
set_option autoImplicit false

theorem edited (b : BitVec 8) : memOf (edit b) = newMem b := by
  funext a
  unfold newMem
  rw [← start_get]
  simp only [memOf, edit, Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_insert, beq_iff_eq]
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem classify {s : State} {x : VA} {pa : Nat} {dev : Bool}
    (hit : probe s (memOf s) x = some (pa, dev)) :
    el0ReadPA? s x = some pa ∧ (ReadAt s x ↔ dev = false) := by
  unfold probe at hit
  cases hc : cfgAt s x with
  | none => simp [hc] at hit
  | some c =>
    let w := translate c (memOf s) ⟨false,true,false,true⟩ x
    cases ho : okResult w with
    | none => dsimp only [w] at ho; simp [hc, ho] at hit
    | some pair =>
      obtain ⟨out, u⟩ := pair
      cases hl : w.leaf with
      | none =>
        dsimp only [w] at ho hl
        simp [hc, ho, hl] at hit
      | some leaf =>
        obtain ⟨l, a, d, t⟩ := leaf
        dsimp only [w] at ho hl
        simp [hc, ho, hl] at hit
        obtain ⟨rfl, rfl⟩ := hit
        have hp : el0ReadPA? s x = some out := by simp [el0ReadPA?, hc, ho]
        refine ⟨hp, fun ok => ok.2.2 c hc l a d t hl, fun normal => ?_⟩
        refine ⟨by rw [hp]; rfl, ⟨c, hc, by rw [hl]; rfl⟩, ?_⟩
        intro c' hc' l' a' d' t' hl'
        rw [hc] at hc'
        cases hc'
        rw [hl] at hl'
        cases hl'
        exact normal

end OSWitness.Standard.NormalLeaf
end
