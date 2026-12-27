/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.SimdStruct
public import IsaWitness.Cycle.Interface.UserSimdStruct
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Lanes.StructureEntryCore

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureEntrySimdStruct` — `UserSimdStructFacts` bridge (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Cycle.Proof.User
open IsaWitness.Cycle.Proof.User.Lanes
namespace OSWitness.Deploy.Execution.Proof.Lanes
set_option autoImplicit false

theorem laneTripleOutcome_of_ec24 {s t : State} (nz : t.regs.PSTATE.EL ≠ 0#2)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 36) :
    LaneTripleOutcome s t :=
  ⟨nz, ec⟩

theorem laneTripleOutcome_of_structureEntry {real : Type} [SailReal real]
    {inv : InventoryWitnesses} {s t : State} (h : StructureEntry real inv s t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) : LaneTripleOutcome s t :=
  ⟨nz, h.2.1⟩

/-- Phase 0 `[F]` `UserSimdStructFacts` instance. -/
theorem userSimdStructFacts_inst (canon : InventoryWitnesses) : UserSimdStructFacts canon where
  laneTriple_cycle := fun _ _ _ _ _ _ _ _ _ _ _ _ nz ec => ⟨nz, ec⟩

end OSWitness.Deploy.Execution.Proof.Lanes
