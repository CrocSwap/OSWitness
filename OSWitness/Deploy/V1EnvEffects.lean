/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.EnvStepFacts
public import OSWitness.Deploy.V1Defs

public section
namespace OSWitness.Deploy.V1
open OSWitness.Contract
set_option autoImplicit false
variable (O : OSContract)

/-- The v1 field includes all six alternatives. The general deployment's
envNamed field supplies only one direction. -/
theorem v1Deploy_envEffects (path fp chip agree mt runs) :
    (v1Deploy O path fp chip agree mt runs).envEffects = EnvStep O := rfl

theorem v1Deploy_admits_flags (path fp chip agree mt runs) (k : O.K) (tid : O.Tid)
    {u v : UserSide} (hw : HwFlagUpdate u v) :
    (v1Deploy O path fp chip agree mt runs).envEffects k tid u k v := by
  rw [v1Deploy_envEffects]
  exact .inr (.inl ⟨rfl, hw⟩)

theorem v1Deploy_rejects_dit (path fp chip agree mt runs) (k k' : O.K)
    (tid : O.Tid) (u : UserSide) :
    ¬ (v1Deploy O path fp chip agree mt runs).envEffects k tid
      { u with regs := { u.regs with dit := 0#1 } } k'
      { u with regs := { u.regs with dit := 1#1 } } := by
  rw [v1Deploy_envEffects]
  intro step
  exact (by decide : (1#1) ≠ 0#1) step.dit

end OSWitness.Deploy.V1
end
