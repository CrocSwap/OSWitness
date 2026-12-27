/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Proof.Entry.SvcHostCall
public import OSWitness.Deploy.Execution.Premises
public import OSWitness.Deploy.Execution.SvcHost

open IsaWitness.Release.Export.Proof.Entry (svcHost_call)
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.Cycle.Proof.User
open OSWitness.Deploy.Execution.Assumptions
open OSWitness.Deploy.Execution.Proof
namespace OSWitness.Deploy.Execution.Proof.Entry
set_option autoImplicit false

/-- Transport the host configuration from cycle start through fetch and SVC setup. -/
theorem svcHost_call_start [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    {canon inv : InventoryWitnesses} {s sF sX u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hCL : ArchFacts.CfgAtControlLocal)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (host : SvcHost s) (start : L1CycleStartPremises357S canon inv s c acc)
    (reach : ReachExec s sF sX drawn w)
    (call : ExecInvW (execWritesFp ([Loc.bInt .SEE] ++ callWrites
      [.checkSupervisorTrap, .callSupervisor, .branchTargetException])) sX u) :
    SvcHost sX ∧ SvcHost u := by
  have hx := svcHost_reachExec_of_cycle hCL hS4 host start reach
  exact ⟨hx, svcHost_call hx call⟩

end OSWitness.Deploy.Execution.Proof.Entry
