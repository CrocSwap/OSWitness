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
The GB10 refinement below models the perf_limited obligation. -/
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


/-- Actual delivered clock at every change of every eligible CPU, including
transient throttling. Use one externally fixed target per CPU across runs.
For a single running frequency across migrations choose a constant target
or restrict placement to one CPU (as in the GB10 evidence procedure). -/
def ConstantForRun {CPU : Type} [Nonempty CPU] (target : CPU → Nat)
    (h : HostInterval (CPU → Clock)) : Prop :=
  h.Throughout fun clocks => ∀ cpu, 0 < target cpu ∧ (clocks cpu).delivered = target cpu

/-- GB10 Linux CPPC policy state. Frequencies are in kHz. The Clock fields
autonomous, minimum, maximum and boost correspond to auto_select,
scaling_min_freq, scaling_max_freq and policy boost. Delivered is the
physical rate, not scaling_cur_freq or an average. -/
structure Cppc where
  clock : Clock
  cppcDriver : Bool
  globalBoost : Bool
  perfLimited : Nat

def clocksOf {CPU : Type} (h : HostInterval (CPU → Cppc)) : HostInterval (CPU → Clock) :=
  let project := fun (p : CPU → Cppc) cpu => (p cpu).clock
  ⟨project h.launch, h.interior.map project, project h.finish⟩

/-- Use acpi_cppc/nominal_freq (MHz) converted to kHz. Require a clean
baseline and unchanged perf_limited, including interior events. Boundary
reads alone cannot witness this interval or exclude hidden clock changes. -/
def GB10 {CPU : Type} [Nonempty CPU] (nominalMHz : CPU → Nat)
    (h : HostInterval (CPU → Cppc)) : Prop :=
  Holds (fun cpu => nominalMHz cpu * 1000) (clocksOf h) ∧
  (∀ cpu, (h.launch cpu).perfLimited = 0) ∧
  h.Throughout fun policies => ∀ cpu,
    (policies cpu).cppcDriver = true ∧ (policies cpu).globalBoost = false ∧
    (policies cpu).perfLimited = (h.launch cpu).perfLimited

end OSWitness.Deploy.FrequencyPin
end
