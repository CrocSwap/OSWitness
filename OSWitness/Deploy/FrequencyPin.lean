/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval

@[expose] public section
namespace OSWitness.Deploy.FrequencyPin
set_option autoImplicit false

/-- FREQ-PIN. CPU indexes all eligible processors. The caller supplies
the processor nominal frequency independently of this run and covers
every change, including hardware delivery and transient throttling.
fixedGovernor means the same fixed governor persists for the run.
Exit perf_limited invalidation remains an external operational duty. -/
structure Clock where
  fixedGovernor : Bool
  boost : Bool
  autonomous : Bool
  minimum : Nat
  maximum : Nat
  delivered : Nat
  throttled : Bool

def Pinned (nominal : Nat) (c : Clock) : Prop :=
  0 < nominal ∧ c.fixedGovernor = true ∧ c.boost = false ∧ c.autonomous = false ∧
  c.minimum = nominal ∧ c.maximum = nominal ∧ c.delivered = nominal ∧ c.throttled = false

def Holds {CPU : Type} [Nonempty CPU] (nominal : CPU → Nat) (h : HostInterval (CPU → Clock)) : Prop :=
  h.Throughout fun clocks => ∀ cpu, Pinned (nominal cpu) (clocks cpu)

end OSWitness.Deploy.FrequencyPin
end
