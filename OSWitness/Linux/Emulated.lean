/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Chip.El0Profile
public import OSWitness.Linux.FaultsDefs
public import OSWitness.Contract.Family.FaultsEmulation
/-!
# C3-2 for Linux: emulated `MRS` (ledger F6)

`do_el0_sys` (`arch/arm64/kernel/traps.c:814`) matches the trapped instruction against its hooks:
- `mrs_handler` (`traps.c:644`; ESR op0 = 3, op1 = 0, CRn = 0, read) → `do_emulate_mrs`
  (`cpufeature.c:4140`). `is_emulated` (`:4085`) accepts CRm = 0 or 2..7; otherwise `SIGILL`.
  - CRm = 0 (`emulate_id_reg`, `:4098`): `MIDR_EL1` (op2 0) = the running core's MIDR
    (`read_cpuid_id`); `MPIDR_EL1` (op2 5) = `SYS_MPIDR_SAFE_VAL` = bit 31 (`sysreg.h:966`);
    `REVIDR_EL1` (op2 6) = 0; any other op2 is `SIGILL`.
  - CRm 2..7 (`emulate_sys_reg`, `:4118`): the sanitized user view `arm64_ftr_reg_user_value` of a
    tracked ID register, or 0 for an untracked one. These are fixed after boot (finalized
    system-wide capabilities); `idValue` is that table, supplied by the deployment.
- `ctr_read_handler` (`traps.c:601`; `CTR_EL0` = (3, 3, 0, 0, 1)): the sanitized `CTR_EL0` user
  value (`ctr`); `CTR_EL0` traps only when the kernel clears `SCTLR_EL1.UCT` (mismatched cores or
  erratum 1542419, whose `DIC`/`IminLine` rewrite `ctr` then includes).
The value goes to `Rt` and PC advances by 4 (`FaultEvent.emulated`, `emulatedRegs`).
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def ctrId : SysRegId := ⟨3, 3, 0, 0, 1⟩

/-- `SYS_MPIDR_SAFE_VAL` (`arch/arm64/include/asm/sysreg.h:966`): bit 31 (RES1) only. -/
def mpidrSafe : BitVec 64 := 0x80000000#64

/-- `is_emulated` (`cpufeature.c:4085`) together with `emulate_id_reg`'s three CRm = 0 registers. -/
def idSpaceEmulated (r : SysRegId) : Bool :=
  r.op0 == 3 && r.op1 == 0 && r.crn == 0 &&
    ((r.crm == 0 && (r.op2 == 0 || r.op2 == 5 || r.op2 == 6)) || (2 ≤ r.crm && r.crm ≤ 7))

/-- The trapped `MRS` reads Linux emulates. -/
def emulates (ent : Entry) : Prop :=
  mrsTrap ent ∧ (idSpaceEmulated (sysRegOf ent) = true ∨ sysRegOf ent = ctrId)

/-- The value of an emulated register other than `MIDR_EL1`, for sanitized ID values `idValue` and
sanitized `CTR_EL0` user value `ctr`. -/
def uniformValue (idValue : SysRegId → BitVec 64) (ctr : BitVec 64) (r : SysRegId) : BitVec 64 :=
  if r = mpidrId then mpidrSafe
  else if r = revidrId then 0#64
  else if r = ctrId then ctr
  else idValue r

/-- The value Linux gives, for a CPU set with MIDRs `midrs`. -/
def emulatedValueWith (midrs : List (BitVec 64)) (idValue : SysRegId → BitVec 64)
    (ctr : BitVec 64) (ent : Entry) (_ : LinuxK) (v : BitVec 64) : Prop :=
  if sysRegOf ent = midrId then v ∈ midrs else v = uniformValue idValue ctr (sysRegOf ent)

/-- The Linux C3 spec with its emulation (land 2 of B3). -/
def faultsEmul (midrs : List (BitVec 64)) (idValue : SysRegId → BitVec 64) (ctr : BitVec 64)
    (rseqOf : LinuxK → Nat → Option RseqReg) : FaultSpec LinuxK Nat :=
  faultsWith emulates (emulatedValueWith midrs idValue ctr) rseqOf

/-- Physical identifiers from the chip profile. -/
def midrA725 : BitVec 64 := IsaWitness.Chip.GB10.midrA725
def midrX925 : BitVec 64 := IsaWitness.Chip.GB10.midrX925
def gb10Midrs : List (BitVec 64) := [midrA725, midrX925]

/-- The measured EL0 table already incorporates kernel sanitization.
Its projection is total and returns zero for unlisted registers. -/
def gb10IdValue (r : SysRegId) : BitVec 64 := OSWitness.Generated.idValue r.crm r.op2

def gb10Ctr : BitVec 64 := OSWitness.Generated.ctr

/-- The Linux C3 spec on GB10 with every core in the CPU set. -/
def gb10Faults (rseqOf : LinuxK → Nat → Option RseqReg) : FaultSpec LinuxK Nat :=
  faultsEmul gb10Midrs gb10IdValue gb10Ctr rseqOf

end OSWitness.Linux
end
