/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NamedEffects
public import OSWitness.Deploy.EnvStepFacts
public import OSWitness.Deploy.Interface

public section
namespace OSWitness.Deploy
open OSWitness.Contract
set_option autoImplicit false
variable {O : OSContract}

theorem DeploymentConstraints.named (d : DeploymentConstraints O) :
    NamedEffects O d.envEffects := d.envNamed

theorem namedEffectsSC (O : OSContract) : NamedEffects O (EnvStepSC O) := by
  intro k tid u k' v h
  rcases h with a | b | c | d | e | f
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl c))
  · exact .inr (.inr (.inr (.inl d)))
  · exact .inr (.inr (.inr (.inr (.inl e))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr f)))))

theorem NamedEffects.dit {effects} (h : NamedEffects O effects)
    {k k' : O.K} {tid : O.Tid} {u v : UserSide} (step : effects k tid u k' v) :
    v.regs.dit = u.regs.dit :=
  (h k tid u k' v step).dit

/-- A plausible weakening that constrains only the kernel, memory and
map would permit DIT changes. It cannot supply envNamed. -/
theorem unnamedEffects (O : OSContract) (k : O.K) (tid : O.Tid) (u : UserSide) :
    ¬ NamedEffects O (fun a _ x b y => b = a ∧ y.mem = x.mem ∧ y.map = x.map) := by
  intro h
  have bad := h.dit (k := k) (k' := k) (tid := tid)
    (u := { u with regs := { u.regs with dit := 0#1 } })
    (v := { u with regs := { u.regs with dit := 1#1 } }) ⟨rfl, rfl, rfl⟩
  exact (by decide : (1#1) ≠ 0#1) bad

end OSWitness.Deploy
end
