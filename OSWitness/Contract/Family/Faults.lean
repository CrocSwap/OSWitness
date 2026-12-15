/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Row
/-!
# Clause family C3. Faults and emulated instructions. Definitions only (spine split, D1563).
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-! ## C3. Faults and emulated instructions -/

inductive FaultClass where
  /-- Resumes at the same PC with the user side unchanged. -/
  | resolved
  /-- `MRS` of `MIDR_EL1` / `ID_AA64*`: the target register gets the sanitized value, PC + 4. -/
  | emulated
  /-- Generates the synchronous signal. -/
  | unresolved (sig : Signal)
  /-- Interrupt or preemption: silent; may migrate cores. -/
  | silent

/-- Phase A placeholder: `classify` and `emulatedValue` are free relations. TODO(C3-1, A-F1):
classification by region membership is the law `FaultsByRegion`; TODO(C3-2, A-F5): `MIDR` from the
CPU set and the sanitized `ID_AA64*` values are not yet stated. -/
-- TODO(ledger F6, C3 Phase B): MPIDR_EL1 and REVIDR_EL1 reads are emulated too (C3 domain).
structure FaultSpec (K Tid : Type) where
  classify : Entry → K → Tid → FaultClass → Prop
  /-- The value an emulated read gives; `MIDR` may be that of any core in the CPU set. -/
  emulatedValue : Entry → K → BitVec 64 → Prop
  /-- The kernel-state step of a resolved fault (residency only; see `ResolveKeepsOutput`). -/
  resolve : Entry → K → Tid → K → Prop
  /-- The effect of a silent event (interrupt, preemption, migration) on the user side and `K`. -/
  silent : UserSide → K → Tid → UserSide → K → Prop

end OSWitness.Contract
end
