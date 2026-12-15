/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView
/-!
# Machine views (DESIGN §3)

Every view is a function of the Sail `State`; none is chosen. Definitions only.
* `userRegs s`: X0-X30, SP_EL0, PC, NZCV, V0-V31 (low 128 bits), FPCR, FPSR, TPIDR_EL0,
  TPIDRRO_EL0 (`IsaWitness.Std.UserView.projRegs`).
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
abbrev UserRegs := IsaWitness.Std.UserView.UserRegs

def userRegs (s : State) : UserRegs := IsaWitness.Std.UserView.projRegs s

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
