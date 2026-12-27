/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserSimdStruct
public import OSWitness.Deploy.Execution.Premises

@[expose] public noncomputable section

namespace OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
set_option autoImplicit false

/-- [F] Lane L5 (`M3`, A40) contract (`CoreFpSupport` parked per D387/D1040). The result of
`laneTriple_cycle` is its last two premises, so it says nothing about the machine step. The theorem with content is
`laneTriple_cycle_universal` in CertiFFI. -/
class UserSimdStructFacts (canon : InventoryWitnesses) : Prop where
  laneTriple_cycle : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor},
    L1CycleStartPremises357S canon inv s c acc → CfgScope s → WitnessedRetry inv s c acc →
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ 0#2 → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 36 →
    LaneTripleOutcome s t

end OSWitness.Deploy.Execution.Assumptions
