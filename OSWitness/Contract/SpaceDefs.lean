/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Family.Space
/-!
# C1 definitions the spine uses (burn-3 S1): locked with the spine, while the C1 family structure
(`Family/Space`) may still grow.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- `userMap` lies within the record: every live mapping is recorded with at least its
permissions. (Pages are faulted in lazily, so a recorded page may be absent.) -/
def MapWithin (region : VA → Option Region) (s : State) : Prop :=
  ∀ va e, userMap s va = some e → ∃ r, region va = some r ∧
    (e.perms.read → r.perms.read) ∧ (e.perms.write → r.perms.write) ∧
    (e.perms.exec → r.perms.exec)

/-- A completed call edits the region set only inside its `mapEdits` ranges (A-F1), under every top byte
(`InBuffersT`, D4701): the program sees a new page at its tagged addresses too, and `MapWithin` wants a
region there. -/
def AddrSpaceSpec.RegionsConfined {K : Type} (sp : AddrSpaceSpec K) (k : K) (e : CallEffect K) :
    Prop :=
  ∀ va, ¬ InBuffersT e.mapEdits va → sp.region e.k' va = sp.region k va

/-- The byte the process owns at `va`: resident through `userMem`, otherwise as stored. -/
def AddrSpaceSpec.content {K : Type} (sp : AddrSpaceSpec K) (k : K) (u : UserSide) (va : VA) :
    Option (BitVec 8) :=
  u.mem va <|> sp.stored k va

/-- The access a data or instruction abort from EL0 made, from its entry: the faulting address and
whether it was a write (ESR.WnR) or an instruction fetch. Only a synchronous entry is an abort; an
asynchronous entry's EC and FAR are stale (D1596, sve-c). `faultAccess` calls cache maintenance a write,
because it looks only at WnR. Linux treats it as a read (it also looks at ESR.CM). -/
inductive AccessKind where
  | read
  | write
  | exec

def faultAccess (ent : Entry) : Option (VA × AccessKind) :=
  if ent.kind = .sync then
    if ent.ec = 0x24#6 then some (ent.far, if ent.esr.getLsbD 6 then .write else .read)
    else if ent.ec = 0x20#6 then some (ent.far, .exec)
    else none
  else none

/-- The region set allows the access. -/
def AddrSpaceSpec.Allows {K : Type} (sp : AddrSpaceSpec K) (k : K) (va : VA) : AccessKind → Prop
  | .read => ∃ r, sp.region k va = some r ∧ r.perms.read = true
  | .write => ∃ r, sp.region k va = some r ∧ r.perms.write = true
  | .exec => ∃ r, sp.region k va = some r ∧ r.perms.exec = true

end OSWitness.Contract
end
