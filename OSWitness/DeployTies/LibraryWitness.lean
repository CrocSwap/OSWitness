/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface
import OSWitness.Standard.V1Witness

/-! Non-vacuity of deployment meanings. The negative states are counterexamples to
the predicates, without any claim that the deployment admits those states. -/
public section
namespace OSWitness.DeployTies
open OSWitness.Contract OSWitness.Deploy ArmFull
open IsaWitness.Std (State)
set_option autoImplicit false

theorem debugSat : ∃ s : State, ExtDebugQuiet s :=
  ⟨OSWitness.Standard.V1W11M.stM, OSWitness.Standard.V1Witness.st_extDebug⟩

set_option maxRecDepth 20000 in
theorem debugFal : ∃ s : State, ¬ ExtDebugQuiet s := by
  let s := { OSWitness.Standard.V1W11M.stM with regs := Register._EDSCR.set 0x4000 OSWitness.Standard.V1W11M.stM.regs }
  refine ⟨s, fun h => ?_⟩
  have hde := h (.sys32 ._EDSCR 14 1 0#1) (by exact List.Mem.head _)
  revert hde
  unfold s
  decide +kernel

private noncomputable def blank : UserSide := ⟨(userSide OSWitness.Standard.V1W11M.stM).regs, fun _ => none, fun _ => none⟩

theorem flagSat : ∃ u v : UserSide, HwFlagUpdate u v :=
  ⟨blank, blank, rfl, rfl, fun _ _ => .inl ⟨rfl, rfl⟩⟩

theorem flagFal : ∃ u v : UserSide, ¬ HwFlagUpdate u v := by
  refine ⟨blank, { blank with mem := fun _ => some 1 }, fun h => ?_⟩
  have e := congrFun h.2.1 0
  change some (1 : BitVec 8) = none at e
  contradiction

end OSWitness.DeployTies
end
