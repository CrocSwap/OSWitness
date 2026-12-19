/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.VdsoRunEdits
public import OSWitness.Standard.VdsoRunWitness

public section
namespace OSWitness.Standard.VdsoRun
open OSWitness.Deploy OSWitness.Deploy.VdsoRun OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

theorem highOnly (r : UserRegs) :
    let v := changeHigh (r.vlow 8)
    v ≠ r.vlow 8 ∧ Restored r (editV8 r v) := by
  dsimp only
  refine ⟨?_, rfl, fun _ _ _ => rfl, ?_⟩
  · intro eq
    have h := congrArg (fun v : BitVec 128 => v.extractLsb' 64 64) eq
    change (changeHigh (r.vlow 8)).extractLsb' 64 64 = _ at h
    unfold changeHigh at h
    have top := BitVec.extractLsb'_append_eq_left
      (a := ~~~((r.vlow 8).extractLsb' 64 64)) (b := (r.vlow 8).extractLsb' 0 64)
    exact BitVec.not_self_ne (by decide) (top.symm.trans h)
  · intro j _ _
    by_cases eq : j = 8
    · subst j
      exact BitVec.extractLsb'_append_eq_right
    · simp [editV8, eq]

theorem rejectIntermediate {b : Option (BitVec 8)} (wrong : b ≠ some 31) :
    ¬ Holds history (middle b) := by
  intro ok
  have atP := ok.2.2.2.2.2 0 (.intermediate 0 0) live rfl
  exact wrong (atP.1 0 31 rfl).1

theorem equalEndpoints :
    (middle (some 30)).mapped 0 .start = sample.mapped 0 .start ∧
    (middle (some 30)).mapped 0 (.boundary 0) = sample.mapped 0 (.boundary 0) ∧
    ¬ Holds history (middle (some 30)) ∧ ¬ Holds history (middle none) :=
  ⟨rfl, rfl, rejectIntermediate (by decide), rejectIntermediate (by decide)⟩

theorem rejectTrampoline : ¬ Holds history (addEntry 8) :=
  fun ok => (ok.2.2.2.1 8 (Or.inl rfl)).2.1 rfl

theorem rejectOutside : ¬ Holds history (addEntry 12) := by
  intro ok
  have bad : ¬ InImage (addEntry 12) 12 := by
    intro h
    exact (by decide : ¬ (12 : VA).toNat + 4 ≤ sample.base.toNat + bytes.length) h.2.2
  exact bad (ok.2.2.2.1 12 (Or.inl rfl)).1

theorem rejectWrongFirst :
    ¬ Holds history (extra (one { nop with pc := 4 })) := by
  intro ok
  have h := ((ok.2.2.2.2.2 0 .start live rfl).2 0 rfl).2 _ (Or.inr rfl)
  exact (by decide : (4 : VA) ≠ 0) (h.2.1 _ [] rfl)

end OSWitness.Standard.VdsoRun
end
