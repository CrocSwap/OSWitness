/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Machine.Views
public import IsaWitness.Cycle.Interface.Boundary
public import IsaWitness.Cycle.Interface.MachinePrimitives
/-!
# Boundaries (DESIGN §3)

* `SailCycleV42 real s t`: one Sail top-level cycle, with the decoder latch cleared first (V4.2).
* `Entry`: an exception taken from EL0: class, ESR, FAR, SVC word, return PC.
* `Resume real u t`: `t` is the exact successful Sail result of an A64 `ERET` from `u`, and `t` is
  at EL0. The `ERET` replay is the content of accepted premise 19 (archive
  `Release/DeploymentPremises12.lean`, `decoded` and `ERET`), stated over any Sail `real`.
A kernel event is everything between an `Entry` and the next `Resume`, or a terminal outcome.
-/
@[expose] public noncomputable section
namespace OSWitness.Machine
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView (elrAt)
open IsaWitness.Std (State)
set_option autoImplicit false

def resetSeeV42 (s : State) : State :=
  IsaWitness.Std.Cycle.seeReset s

def SailCycleV42 (real : Type) [SailReal real] (s t : State) : Prop :=
  IsaWitness.Std.Cycle.machineTop real (resetSeeV42 s) = .ok () t

/-- The kind of an exception taken from EL0 (Doug D1596). An asynchronous entry (IRQ, FIQ, SError)
does not update `ESR_ELx`, so its `ec` is stale and must not be read as a synchronous class. -/
inductive EntryKind where
  | sync
  | irq
  | fiq
  | serror
  deriving DecidableEq

/-- The kind, from the vector the entry took. Vector tables are 2 KiB aligned. The lower-EL groups
(0x400 for AArch64, 0x600 for AArch32) each hold four 0x80 entries: synchronous, IRQ, FIQ and
SError. So bits 8:7 of the PC at the vector give the kind, at any target EL. -/
def entryKindOf (pc : BitVec 64) : EntryKind :=
  match (pc.extractLsb' 7 2).toNat with
  | 0 => .sync
  | 1 => .irq
  | 2 => .fiq
  | _ => .serror

/-- An exception taken from EL0, read from the entry state. -/
structure Entry where
  /-- Synchronous or asynchronous (D1596); `ec`, `esr` and `svc` mean something only for `sync`. -/
  kind : EntryKind
  /-- `ESR_ELx.EC` (bits 31:26). -/
  ec : BitVec 6
  esr : BitVec 64
  far : BitVec 64
  svc : Option (BitVec 32)
  returnPC : BitVec 64

def entryOf (s t : State) : Entry :=
  let r := IsaWitness.Std.Release.Boundary.entryReceipt s t
  { kind := entryKindOf t.regs._PC, ec := r.1.extractLsb' 26 6, esr := r.1, far := r.2.1, svc := r.2.2,
    returnPC := elrAt t.regs }

/-- A cycle from EL0 that takes an exception to a higher level. -/
def EntryStep (real : Type) [SailReal real] (s t : State) : Prop :=
  SailCycleV42 real s t ∧ s.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.EL ≠ 0#2

abbrev eretWord := IsaWitness.Std.Cycle.eretWord
abbrev EretDecoded := IsaWitness.Std.Cycle.EretDecoded

/-- The OS resumes only after a successful ERET that lands at EL0. -/
def Resume (real : Type) [SailReal real] (u t : State) : Prop :=
  IsaWitness.Std.Cycle.eretPrefix real u ∧
  IsaWitness.Std.Cycle.executesInstruction real u t ∧ t.regs.PSTATE.EL = 0#2

end OSWitness.Machine
end
