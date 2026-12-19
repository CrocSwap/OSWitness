/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.VdsoRunEdits
public import OSWitness.Standard.VdsoRunWitness

public section
namespace OSWitness.Standard.VdsoRun
open OSWitness.Deploy OSWitness.Deploy.VdsoRun OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

private theorem extraSafe {x : Invocation} (ok : Holds history (extra x)) :
    Safe (extra x) 0 x :=
  ((ok.2.2.2.2.2 0 .start live rfl).2 0 rfl).2 x (Or.inr rfl)

theorem noPrefixWrite :
    ¬ Holds history (extra (one { nop with sysWrites := ["FPCR"] })) := by
  intro ok
  have e := ((extraSafe ok).2.2 _ (List.mem_cons_self ..)).2.1
  cases e

theorem noFinalWrite :
    ¬ Holds history (extra ⟨initial, [nop, { ret initial with sysWrites := ["DIT"] }]⟩) := by
  intro ok
  have e := ((extraSafe ok).2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.1
  cases e

theorem needReturnSample :
    ¬ Holds history (extra ⟨initial, [nop, { ret initial with returned := none }]⟩) := by
  intro ok
  have e := ((extraSafe ok).2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2.1.mp rfl
  cases e

theorem requireFrame {r : UserRegs} (ok : Holds history (extra (returning r))) :
    Restored initial r :=
  ((extraSafe ok).2.2 (ret r) (by simp [returning])).2.2.2 r rfl

theorem rejectSP : ¬ Holds history (extra (returning (lostSP initial))) :=
  fun ok => BitVec.not_self_ne (by decide) (requireFrame ok).1

theorem rejectX19 : ¬ Holds history (extra (returning (lostX19 initial))) := by
  intro ok
  have eq := (requireFrame ok).2.1 19 (by decide) (by decide)
  exact BitVec.not_self_ne (a := initial.gpr 19) (by decide) eq

theorem rejectD8 :
    ¬ Holds history (extra (returning (editV8 initial (~~~(initial.vlow 8))))) := by
  intro ok
  have eq := (requireFrame ok).2.2 8 (by decide) (by decide)
  change (~~~(initial.vlow 8)).extractLsb' 0 64 = _ at eq
  rw [BitVec.extractLsb'_not_of_lt (by decide)] at eq
  exact BitVec.not_self_ne (by decide) eq

theorem fal : ∃ h i, ¬ Holds h i := ⟨_, _, noPrefixWrite⟩

end OSWitness.Standard.VdsoRun
end
