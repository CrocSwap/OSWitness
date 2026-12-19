/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval

@[expose] public section
namespace OSWitness.Deploy.TlbMaintenance
set_option autoImplicit false

/-- TLBMAINT. For one EL0 access the caller supplies actual translation
results (including attributes and permissions), the current walk and
the matching PTE change for the same address, regime and context.
A missing current walk can represent a cleared PTE. -/
structure Retirement (Translation : Type) where
  old : Translation
  changedAt : Nat
  completedAt : Option Nat
  originalPage : List UInt8
  pageAtUse : List UInt8
  freed : Bool
  copiedFrom : Bool
  reused : Bool

structure Use (Translation : Type) where
  time : Nat
  used : Translation
  current : Option Translation
  retirement : Option (Retirement Translation)

/-- Time is an external total event order. The PTE change precedes use.
A missing completion means TLBI has not yet completed. Supply entire old
page images and account for all lifetime events from change through use. -/
def Allowed {T : Type} (u : Use T) : Prop :=
  u.current = some u.used ∨
  ∃ r, u.retirement = some r ∧ u.used = r.old ∧ r.changedAt < u.time ∧
    (∀ t, r.completedAt = some t → u.time < t) ∧
    r.freed = false ∧ r.copiedFrom = false ∧ r.reused = false ∧
    r.originalPage ≠ [] ∧ r.pageAtUse = r.originalPage

/-- Complete translation history is external, including fetches.
The TLB-off model itself gives no evidence for the stale case. -/
def Holds {T : Type} (h : HostInterval (List (Use T))) : Prop :=
  h.Throughout fun uses => ∀ u ∈ uses, Allowed u

/-- Separate stronger check for a present current mapping. Supply the
actual bytes of the same read or fetch through either translation at the
use time. A cleared PTE needs a separate frame argument. Faithful memory
attribution and coverage of every use remain external. -/
def SameRead {T : Type} (u : Use T) (read : T → Option (List UInt8)) : Prop :=
  Allowed u ∧ ∃ t bytes, u.current = some t ∧ read u.used = some bytes ∧
    bytes ≠ [] ∧ read t = some bytes

end OSWitness.Deploy.TlbMaintenance
end
