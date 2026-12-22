/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.PlatformSelection
public import OSWitness.Deploy.NamedEffectsFacts
public import OSWitness.Deploy.KillExclusionFacts
public import OSWitness.Deploy.ResumeMaintainsFacts

@[expose] public section
namespace OSWitness.Deploy
open OSWitness.Contract
set_option autoImplicit false

/-- Compare the entire selected relation with the deployment. A named
subset alone does not show that every requested effect is admitted.
The signal approvals must come from the deployment ledger. No membership
of a physical execution in this deployment is asserted. -/
structure EffectSelection {O : OSContract} (d : DeploymentConstraints O)
    (p : PlatformSelection)
    (effects : O.K → O.Tid → UserSide → O.K → UserSide → Prop)
    (approved : List Signal) : Prop where
  platform : p.Matches d
  exactEffects : d.envEffects = effects
  kills : KillExclusionsBacked O.exits approved d.excludedKills

variable {O : OSContract} {d : DeploymentConstraints O} {p : PlatformSelection}
  {effects : O.K → O.Tid → UserSide → O.K → UserSide → Prop} {approved : List Signal}

/-- Reuse the proof supplied by the deployment instead of trusting a flag. -/
theorem EffectSelection.named (h : EffectSelection d p effects approved) :
    NamedEffects O effects := by
  rw [← h.exactEffects]
  exact d.named

theorem EffectSelection.resume (h : EffectSelection d p effects approved) :
    ResumeMaintains O.resumeInv d.observers p.reference p.cpus :=
  d.maintains_reference h.platform.1 h.platform.2.1

theorem EffectSelection.no_exclusions (h : EffectSelection d p effects []) :
    d.excludedKills = [] := by
  cases eq : d.excludedKills with
  | nil => rfl
  | cons sig tail =>
    have bad := (h.kills sig (by rw [eq]; exact .head _)).1
    cases bad

theorem EffectSelection.reject_unapproved {sig : Signal}
    (excluded : sig ∈ d.excludedKills) (missing : sig ∉ approved) :
    ¬ EffectSelection d p effects approved :=
  fun h => killExclusion_unbacked O.exits excluded missing h.kills

theorem EffectSelection.reject_unnamed (k : O.K) (tid : O.Tid) (u : UserSide) :
    ¬ EffectSelection d p (fun a _ x b y => b = a ∧ y.mem = x.mem ∧ y.map = x.map) approved :=
  fun h => unnamedEffects O k tid u h.named

theorem EffectSelection.reject_missing {k l : O.K} {tid : O.Tid} {u v : UserSide}
    (required : effects k tid u l v) (missing : ¬ d.envEffects k tid u l v) :
    ¬ EffectSelection d p effects approved := by
  intro h
  rw [h.exactEffects] at missing
  exact missing required

/-- The selected reference must work at every admitted resume, even on
a machine with no optional monitoring facilities. -/
theorem EffectSelection.reject_step {s : IsaWitness.Std.State} {k : O.K}
    {tid : O.Tid} {c : Nat} (inv : O.resumeInv s k tid) (quiet : d.observers.Quiet s)
    (mem : c ∈ p.cpus) (here : p.reference.onCore c s)
    (off : IsaWitness.Std.Cycle.ModelEmulatorOff s) (step : s.regs.PSTATE.SS = 1#1) :
    ¬ EffectSelection d p effects approved := by
  intro h
  exact (by decide : (1#1) ≠ 0#1)
    (step.symm.trans (h.resume s k tid inv quiet c mem here off).noStep)

end OSWitness.Deploy
end
