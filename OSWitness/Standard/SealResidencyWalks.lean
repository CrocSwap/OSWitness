/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.SealResidencyFixture

public section
namespace OSWitness.Standard.SealResidency
open OSWitness.Deploy.SealResidency IsaWitness.Std.Translate
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem asBytes (d : Nat) : memOf (machine d) = fun x => (lookupByte d x).getD 0 := by
  funext x
  have aux (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)) :
      (l.foldl (fun a b => a.insert b.1 b.2) m).get? x =
        l.foldl (fun v b => if b.1 = x then some b.2 else v) (m.get? x) := by
    induction l generalizing m with
    | nil => rfl
    | cons p l ih =>
      simp only [List.foldl_cons, ih (m.insert p.1 p.2)]
      simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, beq_iff_eq]
  have cell : (machine d).mem.get? x = lookupByte d x :=
    (aux (cells d) ∅).trans (by
      rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]
      rfl)
  rw [← cell]
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.get?_eq_getElem?]

theorem homeWalk :
    backing home 37 read = some 131109 ∧ backing home 37 write = some 131109 ∧
    backing home 37 fetch = some 131109 := by
  unfold backing home
  rw [asBytes]
  decide +kernel

theorem movedWalk :
    backing moved 37 read = some 135205 ∧ backing moved 37 write = some 135205 ∧
    backing moved 37 fetch = some 135205 := by
  unfold backing moved
  rw [asBytes]
  decide +kernel

theorem absentWalk :
    backing absent 37 read = none ∧ backing absent 37 write = none ∧
    backing absent 37 fetch = none := by
  unfold backing absent
  rw [asBytes]
  decide +kernel

end OSWitness.Standard.SealResidency
end
