/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.MappedRamDefs
@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace OSWitness.Standard.V1W11M
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

private theorem lookup_aux (x : Nat) (l : List Nat) (m : Std.ExtHashMap Nat (BitVec 8)) :
    (l.foldl (fun a j => a.insert j (byte j)) m).get? x =
      if x ∈ l then some (byte x) else m.get? x := by
  revert m
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : a = x
    · subst a; simp [Std.ExtHashMap.get?_eq_getElem?]
    · simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, h, Ne.symm h]

theorem lookup (x : Nat) :
    stM.mem.get? x = if x ∈ ram then some (byte x) else none := by
  unfold stM
  dsimp only
  rw [lookup_aux, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty]

theorem in_ram (x : Nat) : x ∈ ram ↔ x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000) := by
  simp only [ram, List.mem_append, List.mem_range, List.mem_map]
  constructor
  · rintro (h | ⟨i, hi, rfl⟩) <;> omega
  · rintro (h | h)
    · exact .inl h
    · exact .inr ⟨x - 0x20000, by omega, by omega⟩

theorem mem : memOf stM = byte := by
  funext x
  change stM.mem.getD x 0 = _
  simp only [Std.ExtHashMap.getD_eq_getD_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, lookup]
  split
  · rfl
  · rename_i h
    rw [in_ram] at h
    change 0#8 = byte x
    unfold byte word
    split
    · repeat' first | split | omega | simp
    · rfl

theorem backed (x : Nat) (h : x < 0x4000 ∨ (0x20000 ≤ x ∧ x < 0x21000)) :
    BackedRam stM x := by
  refine ⟨?_, ?_⟩
  · rw [lookup, ite_eq_left ((in_ram x).mpr h)]; rfl
  · unfold isMMIO
    have hx : x >>> 16 = 0 ∨ x >>> 16 = 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rcases hx with hx | hx <;> rw [hx] <;> decide

end OSWitness.Standard.V1W11M
