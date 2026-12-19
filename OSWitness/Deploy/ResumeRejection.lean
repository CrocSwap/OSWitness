/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.ResumeMaintains

public section
namespace OSWitness.Deploy
open OSWitness.Chip
open IsaWitness.Std (State)
set_option autoImplicit false

/-- A raw invariant and observer policy admitting single step cannot
supply maintains, even with an eligible chip state and emulator disabled. -/
theorem resume_reject_step {K Tid : Type} {inv : State → K → Tid → Prop}
    {obs : ObserverPolicy} {chip : ChipAssumptions} {cpus : List Nat}
    {s : State} {k : K} {tid : Tid} {c : Nat}
    (resume : inv s k tid) (quiet : obs.Quiet s) (mem : c ∈ cpus)
    (here : chip.onCore c s) (off : IsaWitness.Std.Cycle.ModelEmulatorOff s)
    (step : s.regs.PSTATE.SS = 1#1) : ¬ ResumeMaintains inv obs chip cpus := by
  intro h
  have no := (h s k tid resume quiet c mem here off).noStep
  exact (by decide : (1#1) ≠ 0#1) (step.symm.trans no)

end OSWitness.Deploy
end
