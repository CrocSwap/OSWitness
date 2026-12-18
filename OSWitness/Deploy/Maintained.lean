/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

/-! The software side of the contract owns these obligations.
The original qualified name keeps the record identical at every client. -/
@[expose] public noncomputable section

namespace IsaWitness.Std.Release
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle
open IsaWitness.Std.UserView IsaWitness.Std.Translate
set_option autoImplicit false

/-- Premises maintained by EL1/EL2 software at every EL0 cycle start. -/
structure OsMaintainedPremises (s : State) : Prop where
  software : KernelMaintainedCfg s.regs
  debugOff : Debug.Off s
  catchQuiet : Exception.CatchQuiet s
  cycleReady : CycleReady s.regs
  syncCfg : UserView.CycleSynchronousEntryConfig s.regs
  memCfg : Mem.Store.MemPremises s
  pmuUserOff : PerfUserAccessOff s
  noStep : s.regs.PSTATE.SS = 0#1
  dataBacked : Cycle.DataMemoryBacked s

end IsaWitness.Std.Release
end
