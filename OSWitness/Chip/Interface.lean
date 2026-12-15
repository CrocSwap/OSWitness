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
`Linux/Ledger/premises.tsv`): Arm's result that data-race-free AArch64 programs have only
sequentially consistent executions. Races and synchronizing accesses are defined in
`Machine/MultiCore` from the Sail event log, at PA.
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

/-- DRF-SC for AArch64 (Arm), trusted (D1548). Take an initial memory and thread starts all of
whose SC runs are race-free (races from the Sail event log, at PA). Then every execution the chip
allows is explained by one SC run from the same memory and starts, with each thread's register
sequence the same. -/
def DrfScAArch64 (real : Type) [SailReal real] (M : MultiCore) : Prop :=
  ∀ init start, (∀ seq, SCRun real init seq → StartsAt start seq → ¬ Race seq) →
    ∀ x, M.allowed init start x →
      ∃ seq, SCRun real init seq ∧ StartsAt start seq ∧
        ∀ n, threadRegs seq n = (x n).map (·.regs)

/-- The chip, for the one Sail `real` the contract's runs use (P1). -/
structure ChipAssumptions (real : Type) [SailReal real] where
  /-- The states of core `c`. -/
  onCore : Nat → State → Prop
  /-- The chip's multi-core executions. -/
  multi : MultiCore
  /-- The trusted premise (D1548). -/
  drfSc : DrfScAArch64 real multi

/-- All cores of `cpus` agree on the EL0 view (A-F5). -/
def ChipAssumptions.AgreeOn {real : Type} [SailReal real] (C : ChipAssumptions real) (cpus : List Nat) : Prop :=
  ∀ c ∈ cpus, ∀ c' ∈ cpus, ∀ s s', C.onCore c s → C.onCore c' s' → idViewOf s = idViewOf s'

end OSWitness.Chip
end
