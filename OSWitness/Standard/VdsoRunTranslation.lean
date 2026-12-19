/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.VdsoRunSample

public section
namespace OSWitness.Standard.VdsoRun
open OSWitness.Deploy OSWitness.Deploy.VdsoRun OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false
open IsaWitness.Std.Translate
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem backing (x : Nat) : live.mem[x]? = cell x := by
  suffices ∀ (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)),
      (l.foldl (fun a p => a.insert p.1 p.2) m)[x]? =
        l.foldl (fun v p => if p.1 = x then some p.2 else v) m[x]? from
    (this cells ∅).trans (by rw [Std.ExtHashMap.getElem?_empty]; rfl)
  intro l
  induction l with
  | nil => intro m; rfl
  | cons p l ih =>
    intro m
    simp only [List.foldl_cons, ih (m.insert p.1 p.2), Std.ExtHashMap.getElem?_insert, beq_iff_eq]

private theorem physical : memOf live = fun a => (cell a).getD 0 := by
  funext a
  rw [← backing]
  simp only [memOf, Std.ExtHashMap.getD_eq_getD_getElem?]
/-- All twelve synthetic bytes have both translations with the intended backing. -/
theorem allBytes : ∀ j : Fin 12,
    el0FetchPA? live (BitVec.ofNat 64 j.val) = some (131072 + j.val) ∧
    el0ReadPA? live (BitVec.ofNat 64 j.val) = some (131072 + j.val) ∧
    live.mem[131072 + j.val]? = bytes[j.val]? := by
  simp only [el0FetchPA?, el0ReadPA?, physical, backing]
  decide +kernel
end OSWitness.Standard.VdsoRun
end
