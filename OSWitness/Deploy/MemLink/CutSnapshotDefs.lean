/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Machine.Views

/-! Partial EL0 register captures. A caller supplies a completion, including
the physical memory and all unrecorded controls. Readback does not establish
that this completion came from the recording. -/
@[expose] public noncomputable section
namespace OSWitness.Deploy.MemLink.Snapshot
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- AArch64 user register fields, decoded at their recorded widths. -/
structure Capture where
  pc : VA
  sp : VA
  x : Fin 31 → BitVec 64
  q : Fin 32 → BitVec 128
  tls : VA
  cr : BitVec 32
  sr : BitVec 32
  n : BitVec 1
  z : BitVec 1
  c : BitVec 1
  v : BitVec 1
  dit : BitVec 1
  ssbs : BitVec 1
  btype : BitVec 2
  il : BitVec 1
  ss : BitVec 1

/-- The remaining bits of each Z register come from the completion. -/
def lower (r : Capture) (s : State) : State :=
  { s with regs := { s.regs with
      _PC := r.pc
      SP_EL0 := r.sp
      gpr := Vector.ofFn r.x
      _Z := Vector.ofFn fun i => BitVec.append ((s.regs._Z[i]).extractLsb' 128 1920) (r.q i)
      FPCR := r.cr.zeroExtend 64
      FPSR := r.sr.zeroExtend 64
      bank_BitVec_64 := s.regs.bank_BitVec_64.set .TPIDR_EL0 r.tls
      PSTATE := { s.regs.PSTATE with
        EL := 0, SP := 0, nRW := 0,
        N := r.n, Z := r.z, C := r.c, V := r.v, SS := r.ss, DIT := r.dit,
        SSBS := r.ssbs, BTYPE := r.btype, IL := r.il } } }

/-- Read back via the OS register projection except for the single-step bit. -/
def read (s : State) : Capture :=
  let u := userRegs s
  ⟨u.pc, u.sp, u.gpr, u.vlow, u.tlsRW, u.fpControl.extractLsb' 0 32,
    u.fpStatus.extractLsb' 0 32, u.n, u.z, u.c, u.v, u.dit, u.ssbs, u.btype, u.il,
    s.regs.PSTATE.SS⟩

/-- The bytes and owners requested at virtual addresses. -/
structure ByteClaim where
  va : VA
  value : BitVec 8
  owner : Nat

/-- A single physical owner map for the whole cut. Two virtual addresses
may share a physical byte only if its contents and ownership agree. -/
def Binds (s : State) (owner : Nat → Option Nat) (c : ByteClaim) (pa : Nat) : Prop :=
  ∃ e, userMap s c.va = some e ∧ e.pa = pa ∧
    s.mem.get? pa = some c.value ∧ owner pa = some c.owner

def CoveredBytes (s : State) (owner : Nat → Option Nat) (cs : List ByteClaim) : Prop :=
  ∀ c ∈ cs, ∃ pa, Binds s owner c pa

end OSWitness.Deploy.MemLink.Snapshot
end
