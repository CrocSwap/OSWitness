/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Machine.MultiCore
public import IsaWitness.Base.Interface.Features
/-!
# Chip assumptions (DESIGN §4, §13 A-F5). Definitions only; GB10 is one instance (later).

A thread may migrate between cores between any two instructions. Every core in the deployment's CPU
set must therefore agree on what EL0 can read of the core directly (CTR_EL0, DCZID_EL0, CNTFRQ_EL0) and on the
Sail feature configuration. MIDR is the exception: its EL0 read is emulated by the C3 row. A chip
that fails this needs emulation rows instead.

`DrfScAArch64` is the ONE trusted premise of the thread model (D1548; ledger
`Linux/Ledger/premises.tsv`): Arm's result that data-race-free AArch64 executions are sequentially
consistent. Here the race-free condition is that every cross-thread conflict is on a location
accessed only by acquire, release or exclusive accesses.
-/
@[expose] public noncomputable section
namespace OSWitness.Chip
open Sail ArmFull IsaWitness.ModelIface.Model OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- What EL0 sees of a core, except MIDR. -/
structure IdView where
  ctr : BitVec 64
  dczid : BitVec 64
  cntfrq : BitVec 64
  features : Feature → Bool

def idViewOf (s : State) : IdView :=
  ⟨s.regs.bank_BitVec_64 .CTR_EL0, s.regs.bank_BitVec_64 .DCZID_EL0,
    s.regs.bank_BitVec_64 .CNTFRQ_EL0, IsaWitness.Std.featureAt s.regs⟩

/-- DRF-SC for AArch64 (Arm), over the chip's multi-core executions. Trusted (D1548). -/
def DrfScAArch64 (real : Type) [SailReal real] (M : MultiCore) : Prop :=
  ∀ x, (∀ va, M.conflict x va → M.syncOnly x va) → ∃ seq, SCRun real (M.states x) seq

structure ChipAssumptions where
  /-- The states of core `c`. -/
  onCore : Nat → State → Prop
  /-- The chip's multi-core executions. -/
  multi : MultiCore
  /-- The trusted premise (D1548). -/
  drfSc : ∀ (real : Type) [SailReal real], DrfScAArch64 real multi

/-- All cores of `cpus` agree on the EL0 view (A-F5). -/
def ChipAssumptions.AgreeOn (C : ChipAssumptions) (cpus : List Nat) : Prop :=
  ∀ c ∈ cpus, ∀ c' ∈ cpus, ∀ s s', C.onCore c s → C.onCore c' s' → idViewOf s = idViewOf s'

end OSWitness.Chip
end
