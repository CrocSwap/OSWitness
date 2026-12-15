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

/-- A completed call edits the region set only inside its `mapEdits` ranges (A-F1). -/
def AddrSpaceSpec.RegionsConfined {K : Type} (sp : AddrSpaceSpec K) (k : K) (e : CallEffect K) :
    Prop :=
  ∀ va, ¬ InBuffers e.mapEdits va → sp.region e.k' va = sp.region k va

/-- The byte the process owns at `va`: resident through `userMem`, otherwise as stored. -/
def AddrSpaceSpec.content {K : Type} (sp : AddrSpaceSpec K) (k : K) (u : UserSide) (va : VA) :
    Option (BitVec 8) :=
  u.mem va <|> sp.stored k va

end OSWitness.Contract
end
