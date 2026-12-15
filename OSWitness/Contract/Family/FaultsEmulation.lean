/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Family.Faults
/-!
# C3-2 laws: emulated system-register reads (A-F5, ledger F6)

A trapped `MRS` (EC 0x18) names its register in `ESR.ISS` as (op0, op1, CRn, CRm, op2) and its
direction in bit 0 (1 = read). The laws here say what `FaultSpec.emulatedValue` may give:
- `MidrIn`: a read of `MIDR_EL1` gives the MIDR of some core in the deployment's CPU set (a thread may
  migrate between any two instructions, so the core is not determined);
- `EmulatedUniform`: any other emulated register reads the same value at every entry and every
  kernel state (system-wide sanitized values; `MPIDR_EL1`, `REVIDR_EL1` included, F6).
-/
@[expose] public section
namespace OSWitness.Contract
open OSWitness.Machine
set_option autoImplicit false

/-- A system register encoding (op0, op1, CRn, CRm, op2). -/
structure SysRegId where
  op0 : Nat
  op1 : Nat
  crn : Nat
  crm : Nat
  op2 : Nat
  deriving DecidableEq, Repr

/-- The register a trapped system instruction names (`ESR_ELx.ISS` for EC 0x18). -/
def sysRegOf (ent : Entry) : SysRegId :=
  ⟨(ent.esr.extractLsb' 20 2).toNat, (ent.esr.extractLsb' 14 3).toNat,
    (ent.esr.extractLsb' 10 4).toNat, (ent.esr.extractLsb' 1 4).toNat,
    (ent.esr.extractLsb' 17 3).toNat⟩

/-- The entry is a trapped `MRS` (a read). -/
def mrsTrap (ent : Entry) : Prop := ent.ec = 0x18#6 ∧ ent.esr.getLsbD 0 = true

def midrId : SysRegId := ⟨3, 0, 0, 0, 0⟩
def mpidrId : SysRegId := ⟨3, 0, 0, 0, 5⟩
def revidrId : SysRegId := ⟨3, 0, 0, 0, 6⟩

variable {K Tid : Type}

/-- C3-2: an emulated `MIDR_EL1` read gives the MIDR of a core in `midrs`. -/
def FaultSpec.MidrIn (F : FaultSpec K Tid) (midrs : List (BitVec 64)) : Prop :=
  ∀ ent k v, sysRegOf ent = midrId → F.emulatedValue ent k v → v ∈ midrs

/-- C3-2, F6: every other emulated register reads one system-wide value. -/
def FaultSpec.EmulatedUniform (F : FaultSpec K Tid) : Prop :=
  ∀ ent ent' k k' v v', sysRegOf ent = sysRegOf ent' → sysRegOf ent ≠ midrId →
    F.emulatedValue ent k v → F.emulatedValue ent' k' v' → v = v'

/-- C3-2: an emulated read has a value (the classification `emulated` is never stuck). -/
def FaultSpec.EmulatedTotal (F : FaultSpec K Tid) : Prop :=
  ∀ ent k tid, F.classify ent k tid .emulated → ∃ v, F.emulatedValue ent k v

end OSWitness.Contract
end
