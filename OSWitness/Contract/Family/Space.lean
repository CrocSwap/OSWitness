/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Row
/-!
# Clause family C1. Address space (DESIGN §5). Definitions only (spine split, D1563).
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-! ## C1. Address space -/

/-- What backs a private mapping (D1542 v1), the vDSO, or a kernel-written page. -/
inductive Backing where
  | anon
  | fileReadOnly (file : Nat) (offset : Nat)
  | fileCopyOnWrite (file : Nat) (offset : Nat)
  | vdso
  | vvar
  | kernelWritten (region : Nat)

/-- The kernel's record of one page of the address space. -/
structure Region where
  perms : Perms
  backing : Backing

/-- `userMap` lies within the record: every live mapping is recorded with at least its
permissions. (Pages are faulted in lazily, so a recorded page may be absent.) -/
def MapWithin (region : VA → Option Region) (s : State) : Prop :=
  ∀ va e, userMap s va = some e → ∃ r, region va = some r ∧
    (e.perms.read → r.perms.read) ∧ (e.perms.write → r.perms.write) ∧
    (e.perms.exec → r.perms.exec)

/-- C1 (A-F1). Ownership is the process's region set (its VMAs), held in ghost `K` and changed
only by the launch and the map-edit rows. `userMap` is the derived view of the PRESENT mappings;
`MapWithin` relates it to the region set. -/
structure AddrSpaceSpec (K : Type) where
  region : K → VA → Option Region
  /-- C1 exec integrity: the bytes EL0 may execute (loaded segments, vDSO, call-made pages). -/
  execAllowed : K → VA → Prop
  /-- C1 residency: the bytes of recorded pages that are not resident (never faulted in, swapped
  out, migrating). A resolved fault restores exactly these bytes. -/
  stored : K → VA → Option (BitVec 8)
  /-- Pages the process released with `MADV_FREE`: the kernel may zero them lazily (A-F2 d). -/
  lazyFree : K → VA → Prop
  /-- The kernel state after a residency change (reclaim, migration, THP, NUMA, lazy free): only
  `stored` and `lazyFree` change (`ResidencyFrame`; burn-3 E-1). -/
  setResidency : K → (VA → Option (BitVec 8)) → (VA → Prop) → K

/-- A completed call edits the region set only inside its `mapEdits` ranges (A-F1). -/
def AddrSpaceSpec.RegionsConfined {K : Type} (sp : AddrSpaceSpec K) (k : K) (e : CallEffect K) :
    Prop :=
  ∀ va, ¬ InBuffers e.mapEdits va → sp.region e.k' va = sp.region k va

/-- The access a data or instruction abort from EL0 made, from its entry: the faulting address and
whether it was a write (ESR.WnR) or an instruction fetch. -/
inductive AccessKind where
  | read
  | write
  | exec

def faultAccess (ent : Entry) : Option (VA × AccessKind) :=
  if ent.ec = 0x24#6 then some (ent.far, if ent.esr.getLsbD 6 then .write else .read)
  else if ent.ec = 0x20#6 then some (ent.far, .exec)
  else none

/-- The region set allows the access. -/
def AddrSpaceSpec.Allows {K : Type} (sp : AddrSpaceSpec K) (k : K) (va : VA) : AccessKind → Prop
  | .read => ∃ r, sp.region k va = some r ∧ r.perms.read = true
  | .write => ∃ r, sp.region k va = some r ∧ r.perms.write = true
  | .exec => ∃ r, sp.region k va = some r ∧ r.perms.exec = true

/-- The byte the process owns at `va`: resident through `userMem`, otherwise as stored. -/
def AddrSpaceSpec.content {K : Type} (sp : AddrSpaceSpec K) (k : K) (u : UserSide) (va : VA) :
    Option (BitVec 8) :=
  u.mem va <|> sp.stored k va

end OSWitness.Contract
end
