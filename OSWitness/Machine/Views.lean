/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView
/-!
# Machine views (DESIGN §3)

Every view is a function of the Sail `State`; none is chosen. Definitions only.
* `userRegs s`: X0-X30, SP_EL0, PC, NZCV, V0-V31 (low 128 bits), FPCR, FPSR, TPIDR_EL0,
  TPIDRRO_EL0 (`IsaWitness.Std.UserView.projRegs`), plus PSTATE.DIT and PSTATE.SSBS (A-F3). At a
  non-EL0 state these read the saved `SPSR_ELx` bits 24 (DIT) and 12 (SSBS), as `projRegs` does for
  NZCV.
* `pacKeysOf s`: the five pointer-authentication keys in the Sail registers (A-F3).
* TBI0 top-byte handling is inside `userMap`: `cfgAt` takes the address-top rule from TCR.
* `userMap s va`: the EL0 stage-1 translation of `va` by walking the live tables: physical
  address, EL0 read/write/execute permission, memory attributes, the leaf's AF and DBM bits, and
  the hardware update an EL0 write performs.
* `userMem s va`: the byte an EL0 read of `va` returns (`el0ReadByte?`).
-/
@[expose] public noncomputable section
namespace OSWitness.Machine
open IsaWitness.Std.Translate IsaWitness.ModelIface.Model
open IsaWitness.Std (State)
set_option autoImplicit false

abbrev VA := BitVec 64
/-- The EL0 user registers: IsaWitness's user view plus PSTATE.DIT, PSTATE.SSBS, PSTATE.BTYPE and
PSTATE.IL. At EL ≠ 0 each is read from the SPSR the exception saved (`spsrAt`), so a resume at the
same user registers restores them (Doug spine change 2, Resume-in-event). -/
structure UserRegs extends IsaWitness.Std.UserView.UserRegs where
  dit : BitVec 1
  ssbs : BitVec 1
  btype : BitVec 2
  il : BitVec 1

def userRegs (s : State) : UserRegs :=
  let atEL0 := s.regs.PSTATE.EL == 0#2
  let spsr := IsaWitness.Std.UserView.spsrAt s.regs
  { IsaWitness.Std.UserView.projRegs s with
    dit := if atEL0 then s.regs.PSTATE.DIT else spsr.extractLsb' 24 1
    ssbs := if atEL0 then s.regs.PSTATE.SSBS else spsr.extractLsb' 12 1
    btype := if atEL0 then s.regs.PSTATE.BTYPE else spsr.extractLsb' 10 2
    il := if atEL0 then s.regs.PSTATE.IL else spsr.extractLsb' 20 1 }

/-- The pointer-authentication keys (each `Hi ++ Lo`). -/
structure PacKeys where
  apia : BitVec 128
  apib : BitVec 128
  apda : BitVec 128
  apdb : BitVec 128
  apga : BitVec 128
  deriving DecidableEq

def pacKeysOf (s : State) : PacKeys :=
  let k := fun hi lo => (s.regs.bank_BitVec_64 hi) ++ (s.regs.bank_BitVec_64 lo)
  { apia := k .APIAKeyHi_EL1 .APIAKeyLo_EL1, apib := k .APIBKeyHi_EL1 .APIBKeyLo_EL1,
    apda := k .APDAKeyHi_EL1 .APDAKeyLo_EL1, apdb := k .APDBKeyHi_EL1 .APDBKeyLo_EL1,
    apga := k .APGAKeyHi_EL1 .APGAKeyLo_EL1 }

/-- EL0 permissions of one mapping. -/
structure Perms where
  read : Bool
  write : Bool
  exec : Bool
  deriving DecidableEq

/-- One EL0 mapping as the live tables give it. -/
structure MapEntry where
  pa : Nat
  perms : Perms
  attrs : Attrs
  /-- Descriptor bit 10 (access flag) of the leaf. -/
  af : Bool
  /-- Descriptor bit 51 (dirty bit modifier) of the leaf. -/
  dbm : Bool
  /-- The leaf update (AF set, dirty state) an EL0 write performs, if any. -/
  writeUpdate : Option LeafUpdate

/-- The EL0 data-read translation of `va`. -/
def readTranslation (s : State) (va : VA) : Option Result :=
  (cfgAt s va).map fun c =>
    translate c (memOf s) { fetch := false, read := true, write := false, aligned := true } va

/-- The EL0 instruction-fetch translation of `va`. -/
def fetchTranslation (s : State) (va : VA) : Option Result :=
  (cfgAt s va).map fun c =>
    translate c (memOf s) { fetch := true, read := false, write := false, aligned := true } va

/-- The physical address and attributes of the single successful result. -/
def okAttrs (r : Result) : Option (Nat × Attrs) :=
  match r.alts with
  | [{ outcome := .ok pa a _ _, update := _ }] => some (pa, a)
  | _ => none

/-- `userMap s va`: `none` when neither an EL0 read nor an EL0 fetch of `va` succeeds. -/
def userMap (s : State) (va : VA) : Option MapEntry := do
  let r ← (readTranslation s va).filter (fun r => (okAttrs r).isSome) <|> fetchTranslation s va
  let (pa, a) ← okAttrs r
  let desc := (r.leaf.map fun l => l.2.2.1).getD 0
  pure { pa := pa
         perms := ⟨(el0ReadPA? s va).isSome, (el0Write? s va).isSome, (el0FetchPA? s va).isSome⟩
         attrs := a
         af := desc.getLsbD 10
         dbm := desc.getLsbD 51
         writeUpdate := (el0Write? s va).bind Prod.snd }

def userMem (s : State) (va : VA) : Option (BitVec 8) := el0ReadByte? s va

end OSWitness.Machine
end
