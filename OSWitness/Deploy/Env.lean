/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Laws
/-!
# External effects during EL0 execution (DESIGN §7, §13 A-F2). Definitions only.

The frame rule covers `userRegs`, `userMem` and `userMap`. What the kernel and hardware do while EL0
runs is part of the contract, as named, confined effects:
(a) vvar/vDSO data-page updates under the time contract; (b) hardware AF/DBM updates; (c) reclaim,
migration, THP collapse and NUMA PTE edits, which keep every byte the process owns (through
`stored`); (d) `MADV_FREE` lazy zeroing of the released range; the rseq updates (A-F4); (A-F7, D1548)
peers' writes to their own footprints and the synchronization locations; and signals from outside that become
pending (D4764).
-/
@[expose] public noncomputable section
namespace OSWitness.Deploy
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable (O : OSContract)

/-- A kernel update of the vvar pages: confined to the kernel-updated regions up to top-byte aliases
(`MemConfinedT`: under TBI a store is seen at every alias, D2475). -/
def VvarUpdate (k : O.K) (u u' : UserSide) : Prop :=
  u'.regs = u.regs ∧ u'.map = u.map ∧ MemConfinedT (O.provided.kernelRegions k) u.mem u'.mem ∧
    O.provided.timeOK k u u'

def HwFlagUpdate (u u' : UserSide) : Prop :=
  u'.regs = u.regs ∧ u'.mem = u.mem ∧ MapConfined [] u.map u'.map

/-- Present mappings stay inside the region set. -/
def MapInRegions (k : O.K) (m : VA → Option MapEntry) : Prop :=
  ∀ va e, m va = some e → ∃ r, O.space.region k va = some r ∧
    (e.perms.read → r.perms.read) ∧ (e.perms.write → r.perms.write) ∧ (e.perms.exec → r.perms.exec)

def ContentPreserving (k k' : O.K) (u u' : UserSide) : Prop :=
  (∃ st lz, k' = O.space.setResidency k st lz ∧ ∀ va, lz va → O.space.lazyFree k va) ∧ u'.regs = u.regs ∧
    (∀ va, O.space.region k' va = O.space.region k va) ∧
    (∀ va, O.space.content k' u' va = O.space.content k u va) ∧ MapInRegions O k' u'.map

def LazyZero (k k' : O.K) (u u' : UserSide) : Prop :=
  (∃ st lz, k' = O.space.setResidency k st lz ∧ ∀ va, lz va → O.space.lazyFree k va) ∧ u'.regs = u.regs ∧ (∀ va, O.space.region k' va = O.space.region k va) ∧ MapInRegions O k' u'.map ∧
    ∀ va, O.space.content k' u' va = O.space.content k u va ∨
      (O.space.lazyFree k va ∧ O.space.content k' u' va = some 0#8)

/-- A signal from outside becomes pending. The user side stays. It is delivered at a later return to the program.
A deployment that lists its own, fewer effects has no arrivals; that is then its own assumption. -/
def SignalArrival (k k' : O.K) (u u' : UserSide) : Prop := O.signals.arrive k k' ∧ u' = u

/-- One named external effect on thread `tid`'s user side. -/
def EnvStep (k : O.K) (tid : O.Tid) (u : UserSide) (k' : O.K) (u' : UserSide) : Prop :=
  (k' = k ∧ VvarUpdate O k u u') ∨ (k' = k ∧ HwFlagUpdate u u') ∨ ContentPreserving O k k' u u' ∨
    LazyZero O k k' u u' ∨ (k' = k ∧ RseqUpdate (O.threads.rseq k tid) u u') ∨
    (k' = k ∧ O.PeerWrite k tid u u') ∨ SignalArrival O k k' u u'

/-- The named effects of the environment itself, WITHOUT peer writes (burn-3 V2). In an SC run,
peers' writes are their own cycles; `PeerWrite` belongs only to the per-thread view. -/
def EnvStepSC (k : O.K) (tid : O.Tid) (u : UserSide) (k' : O.K) (u' : UserSide) : Prop :=
  (k' = k ∧ VvarUpdate O k u u') ∨ (k' = k ∧ HwFlagUpdate u u') ∨ ContentPreserving O k k' u u' ∨
    LazyZero O k k' u u' ∨ (k' = k ∧ RseqUpdate (O.threads.rseq k tid) u u') ∨ SignalArrival O k k' u u'

end OSWitness.Deploy
end
