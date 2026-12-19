/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Chip.Interface

public section
namespace OSWitness.Deploy
open OSWitness.Chip
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Compare two inhabited CPU views before supplying an agreement proof.
A second CPU can break agreement even when the first CPU alone passes. -/
theorem chipPair_agree_iff (s t : State) :
    (ChipAssumptions.mk (fun c u => u = if c = 0 then s else t)).AgreeOn [0, 1] ↔
      idViewOf s = idViewOf t := by
  constructor
  · intro h
    exact h 0 (by decide) 1 (by decide) s t rfl rfl
  · intro eq i _ j _ u v hu hv
    change u = (if i = 0 then s else t) at hu
    change v = (if j = 0 then s else t) at hv
    rw [hu, hv]
    split <;> split
    · rfl
    · exact eq
    · exact eq.symm
    · rfl

theorem chipPair_first (s t : State) :
    (ChipAssumptions.mk (fun c u => u = if c = 0 then s else t)).AgreeOn [0] := by
  intro i hi j hj u v hu hv
  have a : i = 0 := List.mem_singleton.mp hi
  have b : j = 0 := List.mem_singleton.mp hj
  subst i j
  exact congrArg idViewOf (hu.trans hv.symm)

theorem chipPair_reject_ctr (s t : State) (diff : (idViewOf s).ctr ≠ (idViewOf t).ctr) :
    ¬ (ChipAssumptions.mk (fun c u => u = if c = 0 then s else t)).AgreeOn [0, 1] :=
  fun h => diff (congrArg IdView.ctr ((chipPair_agree_iff s t).mp h))

end OSWitness.Deploy
end
