/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval

@[expose] public section
namespace OSWitness.Deploy.TlbMaintenance
set_option autoImplicit false

/-- One byte stored by the program itself through the old translation. -/
structure OwnStore where
  time : Nat
  offset : Nat
  byte : UInt8

/-- TLBMAINT. For one EL0 access the caller supplies actual translation
results (including attributes and permissions), the current walk and
the matching PTE change for the same address, regime and context.
A missing current walk can represent a cleared PTE.
`copiedFrom`: its content was taken for a new page that replaces it. A write-out to swap does not count.
`stores` lists, in order, every byte the program itself stored to this page
through the old translation since the PTE change. -/
structure Retirement (Translation : Type) where
  old : Translation
  changedAt : Nat
  completedAt : Option Nat
  originalPage : List UInt8
  pageAtUse : List UInt8
  freed : Bool
  copiedFrom : Bool
  reused : Bool
  stores : List OwnStore

/-- The original page with the given stores applied in order. -/
def applied (page : List UInt8) (stores : List OwnStore) : List UInt8 :=
  stores.foldl (fun p s => p.set s.offset s.byte) page

/-- What the old page must hold at time `n`: only the program's own stores changed it. -/
def Retirement.pageAt {T : Type} (r : Retirement T) (n : Nat) : List UInt8 :=
  applied r.originalPage (r.stores.filter (·.time < n))

/-- The stores are in time order, after the PTE change, before the flush is complete and inside
the page. That the list is true and complete is external: a change by somebody else that is listed
as an own store is not noticed here. -/
def Retirement.StoresOK {T : Type} (r : Retirement T) : Prop :=
  r.stores.Pairwise (fun a b => a.time ≤ b.time) ∧
    ∀ s ∈ r.stores, r.changedAt < s.time ∧ (∀ t, r.completedAt = some t → s.time < t) ∧
      s.offset < r.originalPage.length

structure Use (Translation : Type) where
  time : Nat
  used : Translation
  current : Option Translation
  retirement : Option (Retirement Translation)

/-- Time is an external total event order. The PTE change precedes use.
A missing completion means TLBI has not yet completed. Supply entire old
page images and account for all lifetime events from change through use.
A store is a use too, so it must be allowed itself. -/
def Allowed {T : Type} (u : Use T) : Prop :=
  u.current = some u.used ∨
  ∃ r, u.retirement = some r ∧ u.used = r.old ∧ r.changedAt < u.time ∧
    (∀ t, r.completedAt = some t → u.time < t) ∧
    r.freed = false ∧ r.copiedFrom = false ∧ r.reused = false ∧
    r.originalPage ≠ [] ∧ r.StoresOK ∧
    r.pageAtUse = r.pageAt u.time

/-- The kernel's copy of the old page, or its last look at it before a merge or a write to swap. -/
structure Copy where
  time : Nat
  bytes : List UInt8

/-- No own store is lost: the copy is taken after all of them and holds the page as it is then. -/
def CopyKeeps {T : Type} (r : Retirement T) (c : Copy) : Prop :=
  r.StoresOK ∧ (∀ s ∈ r.stores, s.time < c.time) ∧ c.bytes = r.pageAt c.time

/-- What happens at one sampling position: the uses, and the copies with the retirement they belong to. -/
structure Point (Translation : Type) where
  uses : List (Use Translation)
  copies : List (Retirement Translation × Copy)

/-- Complete translation history is external, including fetches and every copy.
The retirement given with a copy must carry the same full store list as the uses of that page: nothing
here links them, the supplier must.
The TLB-off model itself gives no evidence for the stale case. -/
def Holds {T : Type} (h : HostInterval (Point T)) : Prop :=
  h.Throughout fun p => (∀ u ∈ p.uses, Allowed u) ∧ ∀ x ∈ p.copies, CopyKeeps x.1 x.2

/-- Separate stronger check for a present current mapping. Supply the
actual bytes of the same read or fetch through either translation at the
use time. A cleared PTE needs a separate frame argument. Faithful memory
attribution and coverage of every use remain external. -/
def SameRead {T : Type} (u : Use T) (read : T → Option (List UInt8)) : Prop :=
  Allowed u ∧ ∃ t bytes, u.current = some t ∧ read u.used = some bytes ∧
    bytes ≠ [] ∧ read t = some bytes

end OSWitness.Deploy.TlbMaintenance
end
