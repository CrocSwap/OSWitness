/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Event
/-!
# The contract's laws (DESIGN §5, §13). Definitions only: each is a Prop an OS instance proves.

Data (`OSContract`) and laws are separate. `OSInstance` pairs a contract with proofs of its laws.
Every law `OSContract.Laws` names is defined in this spine file (burn-3 S1, D1570); family files
hold only structures and additional family laws.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract)

/-- Every completed call obeys the frame rule on `userRegs`, `userMem` and `userMap` (A-F2). -/
def OSContract.CallsFramed : Prop :=
  ∀ n row, O.calls.row n = some row → row.Framed

/-- Every completed call edits the region set only in its `mapEdits` (A-F1). -/
def OSContract.RegionsFramed : Prop :=
  ∀ n row, O.calls.row n = some row → ∀ i e u', row i (.done e u') →
    O.space.RegionsConfined i.k e

/-- C0 at every resume: the generic shape, and the present mappings inside the region set. -/
def OSContract.ResumeShape : Prop :=
  ∀ s k tid, O.resumeInv s k tid → ResumeBase s ∧ MapWithin (O.space.region k) s

/-- Every resume satisfies the resuming thread's C0 invariant (A-F7). -/
def OSContract.ResumesNamed : Prop :=
  ∀ s t k tid r tid' k', O.Event s t k tid (.resume r tid' k') → O.resumeInv r k' tid'

/-- A-F7 (D1548): footprints of distinct threads are disjoint, and synchronization locations lie
outside every footprint, in every state satisfying the invariant (D1602). -/
def OSContract.FootprintsDisjoint : Prop :=
  (∀ k, O.inv k → ∀ tid tid' va, tid ≠ tid' → O.threads.footprint k tid va →
    ¬ O.threads.footprint k tid' va) ∧
  (∀ k, O.inv k → ∀ tid va, O.threads.syncLocs k va → ¬ O.threads.footprint k tid va)

/-- R2: parking changes only the thread's wait state: regions and stored bytes are kept. -/
def OSContract.ParkFrame : Prop :=
  ∀ k tid w va, O.space.region (O.threads.park k tid w) va = O.space.region k va ∧
    O.space.stored (O.threads.park k tid w) va = O.space.stored k va

/-- E-1: a residency change sets `stored` and `lazyFree` and keeps everything else the contract
reads of `K`. -/
def OSContract.ResidencyFrame : Prop :=
  ∀ k st lz, let k' := O.space.setResidency k st lz
    (∀ va, O.space.stored k' va = st va) ∧ (∀ va, O.space.lazyFree k' va ↔ lz va) ∧
    (∀ va, O.space.region k' va = O.space.region k va) ∧
    (∀ va, O.space.execAllowed k' va ↔ O.space.execAllowed k va) ∧
    O.exits.stdout k' = O.exits.stdout k ∧ O.exits.stderr k' = O.exits.stderr k ∧
    O.threads.threads k' = O.threads.threads k ∧
    (∀ tid, O.threads.saved k' tid = O.threads.saved k tid ∧
      O.threads.pacKeys k' tid = O.threads.pacKeys k tid ∧
      O.threads.taggedAddrCtrl k' tid = O.threads.taggedAddrCtrl k tid ∧
      O.threads.rseq k' tid = O.threads.rseq k tid ∧
      (∀ va, O.threads.footprint k' tid va ↔ O.threads.footprint k tid va)) ∧
    (∀ va, O.threads.syncLocs k' va ↔ O.threads.syncLocs k va) ∧
    (∀ sig, O.signals.action k' sig = O.signals.action k sig) ∧
    (∀ tid sig, (O.signals.pending k' tid sig ↔ O.signals.pending k tid sig) ∧
      (O.signals.blocked k' tid sig ↔ O.signals.blocked k tid sig)) ∧
    O.provided.kernelRegions k' = O.provided.kernelRegions k

/-- E-2: in every state satisfying the invariant (D1602; burn-3 F-B3-1), the kernel-updated regions
are exactly the vvar- and kernel-written-backed regions, and none is user-writable. -/
def OSContract.KernelRegionsVvar : Prop :=
  ∀ k, O.inv k → ∀ va, InBuffers (O.provided.kernelRegions k) va ↔
    ∃ r, O.space.region k va = some r ∧ (r.backing = .vvar ∨ ∃ n, r.backing = .kernelWritten n) ∧
      r.perms.write = false

/-- A data or instruction abort is resolved only inside a region that allows the access, and an
access the region set does not allow raises SIGSEGV (A-F1). -/
def OSContract.FaultsByRegion : Prop :=
  ∀ ent k tid va acc, faultAccess ent = some (va, acc) →
    (O.faults.classify ent k tid .resolved → O.space.Allows k va acc) ∧
    (¬ O.space.Allows k va acc → O.faults.classify ent k tid (.unresolved ⟨11⟩))

/-- A silent event changes the user side only by the thread's rseq update (A-F4). -/
def OSContract.SilentRseq : Prop :=
  ∀ u k tid u' k', O.faults.silent u k tid u' k' → RseqUpdate (O.threads.rseq k tid) u u'

/-- At every resume, the Sail key registers hold the resuming thread's keys (A-F3). -/
def OSContract.ResumeKeys : Prop :=
  ∀ s k tid, O.resumeInv s k tid → pacKeysOf s = O.threads.pacKeys k tid

/-- The launch state: EL0 C0 shape, BTYPE clear, the launch DIT/SSBS, the thread's keys (A-F3). -/
def OSContract.LaunchShape : Prop :=
  ∀ s k tid, O.launch.init s k tid →
    ResumeBase s ∧ s.regs.PSTATE.BTYPE = 0#2 ∧ s.regs.PSTATE.DIT = O.launch.launchDit ∧
    O.launch.launchSsbs s.regs.PSTATE.SSBS ∧ pacKeysOf s = O.threads.pacKeys k tid

/-- burn-3 V5'(ii), D1570: a call that sets footprints (`footprintCalls`, e.g. `mmap`) sets them as a
function of its input and its user-visible result, so the footprint choice is not demonic. -/
def OSContract.FootprintCallsDetermined : Prop :=
  ∀ n row, O.calls.row n = some row → n ∈ O.threads.footprintCalls →
    ∀ i e₁ e₂ u₁ u₂, row i (.done e₁ u₁) → row i (.done e₂ u₂) → u₁ = u₂ →
      (∀ tid va, O.threads.footprint e₁.k' tid va ↔ O.threads.footprint e₂.k' tid va) ∧
      (∀ va, O.threads.syncLocs e₁.k' va ↔ O.threads.syncLocs e₂.k' va)

/-- A-F7b: a completed call writes only inside the buffers it declares. The inclusion is between
declared buffer sets (raw VAs); it implies the inclusion of their top-byte closures, the bytes a
call may actually change under TBI (`InBuffersT`, D2475/D2476; `rowWritesDeclaredT`). -/
def OSContract.RowWritesDeclared : Prop :=
  ∀ n row, O.calls.row n = some row → ∀ i e u', row i (.done e u') →
    ∀ va, InBuffers e.writes va → InBuffers (O.calls.writesOf n i.args) va

/-- Two call inputs that agree on everything except user memory outside `bs`. -/
def SameOutside {K Tid : Type} (bs : List Buffer) (i i' : CallInput K Tid) : Prop :=
  i'.args = i.args ∧ i'.k = i.k ∧ i'.tid = i.tid ∧ i'.user.regs = i.user.regs ∧
    i'.user.map = i.user.map ∧ ∀ va, InBuffers bs va → i'.user.mem va = i.user.mem va

/-- A-F7b/V4: a row reads user memory only inside its declared reads. Its result depends only on
memory there: the same return, writes and kernel state (and the same bytes in its write buffers),
or the same non-completing result. -/
def OSContract.RowReadsDeclared : Prop :=
  ∀ n row, O.calls.row n = some row → ∀ i i', SameOutside (O.calls.readsOf n i.args) i i' →
    (∀ e u', row i (.done e u') → ∃ u'', row i' (.done e u'') ∧
      ∀ va, InBuffers e.writes va → u''.mem va = u'.mem va) ∧
    (∀ key, row i (.block key) → row i' (.block key)) ∧
    (∀ kind ws u', row i (.restart kind ws u') → ∃ u'', row i' (.restart kind ws u'') ∧
      ∀ va, InBuffers ws va → u''.mem va = u'.mem va) ∧
    (∀ t, row i (.terminal t) → row i' (.terminal t))

/-- A-F7b/V4: declared synchronization buffers are single aligned 32-bit words (futex words), and only
`syncCalls` declare any. -/
def OSContract.SyncOfWords : Prop :=
  ∀ n args, (n ∉ O.calls.syncCalls → O.calls.syncOf n args = []) ∧
    ∀ b ∈ O.calls.syncOf n args, b.len = 4 ∧ b.base.toNat % 4 = 0

/-- A-F7 grounding: rows of calls outside `footprintCalls` keep every footprint, and no row changes
the synchronization locations (they change only at launch and by the A-F7c ghost steps). -/
def OSContract.FootprintsByCalls : Prop :=
  ∀ n row, O.calls.row n = some row → ∀ i e u', row i (.done e u') →
    (n ∉ O.threads.footprintCalls →
      ∀ tid va, O.threads.footprint e.k' tid va ↔ O.threads.footprint i.k tid va) ∧
    (∀ va, O.threads.syncLocs e.k' va ↔ O.threads.syncLocs i.k va)

/-- A-F7c: everything the contract reads of `K`, other than footprints, `syncLocs` and
`declaredBy`, is the same in `k` and `k'`. -/
def OSContract.SameButSync (k k' : O.K) : Prop :=
  (∀ va, O.space.region k' va = O.space.region k va) ∧
  (∀ va, O.space.stored k' va = O.space.stored k va) ∧
  (∀ va, O.space.lazyFree k' va ↔ O.space.lazyFree k va) ∧
  (∀ va, O.space.execAllowed k' va ↔ O.space.execAllowed k va) ∧
  O.exits.stdout k' = O.exits.stdout k ∧ O.exits.stderr k' = O.exits.stderr k ∧
  O.threads.threads k' = O.threads.threads k ∧
  (∀ tid, O.threads.saved k' tid = O.threads.saved k tid ∧
    O.threads.pacKeys k' tid = O.threads.pacKeys k tid ∧
    O.threads.taggedAddrCtrl k' tid = O.threads.taggedAddrCtrl k tid ∧
    O.threads.rseq k' tid = O.threads.rseq k tid) ∧
  (∀ sig, O.signals.action k' sig = O.signals.action k sig) ∧
  (∀ tid sig, (O.signals.pending k' tid sig ↔ O.signals.pending k tid sig) ∧
    (O.signals.blocked k' tid sig ↔ O.signals.blocked k tid sig)) ∧
  O.provided.kernelRegions k' = O.provided.kernelRegions k

/-- A-F7c: declare moves `bs` (inside `tid`'s own footprint) to `syncLocs`, recorded as `tid`'s;
retire moves `tid`'s own declared locations back. Other threads' footprints are kept. These are
set-level bookkeeping over raw VAs (not content). Convention (D2475): a content clause over such a
set uses its top-byte interior or closure (`InBuffersT`), since under TBI a store is seen at every
alias. -/
def OSContract.SyncGhostFrame : Prop :=
  (∀ k tid bs, (∀ va, InBuffers bs va → O.threads.footprint k tid va) →
    let k' := O.threads.declare k tid bs
    O.SameButSync k k' ∧
    (∀ va, O.threads.footprint k' tid va ↔ O.threads.footprint k tid va ∧ ¬ InBuffers bs va) ∧
    (∀ va, O.threads.syncLocs k' va ↔ O.threads.syncLocs k va ∨ InBuffers bs va) ∧
    (∀ va, (InBuffers bs va → O.threads.declaredBy k' va = some tid) ∧
      (¬ InBuffers bs va → O.threads.declaredBy k' va = O.threads.declaredBy k va)) ∧
    (∀ tid' va, tid' ≠ tid → (O.threads.footprint k' tid' va ↔ O.threads.footprint k tid' va))) ∧
  (∀ k tid bs, (∀ va, InBuffers bs va → O.threads.syncLocs k va ∧ O.threads.declaredBy k va = some tid) →
    let k' := O.threads.retire k tid bs
    O.SameButSync k k' ∧
    (∀ va, O.threads.footprint k' tid va ↔ O.threads.footprint k tid va ∨ InBuffers bs va) ∧
    (∀ va, O.threads.syncLocs k' va ↔ O.threads.syncLocs k va ∧ ¬ InBuffers bs va) ∧
    (∀ va, (InBuffers bs va → O.threads.declaredBy k' va = none) ∧
      (¬ InBuffers bs va → O.threads.declaredBy k' va = O.threads.declaredBy k va)) ∧
    (∀ tid' va, tid' ≠ tid → (O.threads.footprint k' tid' va ↔ O.threads.footprint k tid' va)))

/-- One ghost step of thread `tid` (A-F7c), with its precondition. -/
def OSContract.GhostSync (tid : O.Tid) (k k' : O.K) : Prop :=
  (∃ bs, (∀ va, InBuffers bs va → O.threads.footprint k tid va) ∧ k' = O.threads.declare k tid bs) ∨
  (∃ bs, (∀ va, InBuffers bs va → O.threads.syncLocs k va ∧ O.threads.declaredBy k va = some tid) ∧
    k' = O.threads.retire k tid bs)

/-- Any number of `tid`'s ghost steps. -/
inductive OSContract.GhostStar (tid : O.Tid) : O.K → O.K → Prop
  | refl {k : O.K} : OSContract.GhostStar tid k k
  | step {k k' k'' : O.K} : O.GhostSync tid k k' → OSContract.GhostStar tid k' k'' →
      OSContract.GhostStar tid k k''

/-! ## The instance invariant (Doug D1602) -/

/-- The invariant holds at launch. -/
def OSContract.InvLaunch : Prop :=
  ∀ s k tid, O.launch.init s k tid → O.inv k

/-- Every kernel event keeps the invariant (resume and block outcomes alike). -/
def OSContract.InvEvent : Prop :=
  ∀ s t k tid o k', O.inv k → O.Event s t k tid o → o.kOf = some k' → O.inv k'

/-- Every A-F7c ghost step keeps the invariant. -/
def OSContract.InvGhost : Prop :=
  ∀ tid k k', O.inv k → O.GhostSync tid k k' → O.inv k'

/-- Every residency change (the content-preserving environment effects) keeps the invariant. -/
def OSContract.InvResidency : Prop :=
  ∀ k st lz, O.inv k → O.inv (O.space.setResidency k st lz)

/-- The kernel steps that are not calls keep footprints and synchronization locations. -/
def OSContract.StepsKeepFootprints : Prop :=
  let same := fun (k k' : O.K) => (∀ tid va, O.threads.footprint k' tid va ↔ O.threads.footprint k tid va) ∧
    (∀ va, O.threads.syncLocs k' va ↔ O.threads.syncLocs k va)
  (∀ k tid r, same k (O.threads.save k tid r)) ∧ (∀ k tid w, same k (O.threads.park k tid w)) ∧
  (∀ u k tid sig u' k', O.signals.deliver u k tid sig u' k' → same k k') ∧
  (∀ u k tid u' k', O.faults.silent u k tid u' k' → same k k') ∧
  (∀ ent k tid k', O.faults.resolve ent k tid k' → same k k') ∧
  (∀ u k tid u' k', O.signals.sigreturn u k tid u' k' → same k k') ∧
  (∀ k tid sig k', O.signals.dequeue k tid sig k' → same k k')

/-! ## Observable output (R3) -/

def OSContract.Output (k : O.K) : List (BitVec 8) × List (BitVec 8) :=
  (O.exits.stdout k, O.exits.stderr k)

/-- C7: the process starts with no output. -/
def OSContract.LaunchOutputEmpty : Prop :=
  ∀ s k tid, O.launch.init s k tid → O.exits.stdout k = [] ∧ O.exits.stderr k = []

/-- Rows of calls outside `outputCalls` keep the output. -/
def OSContract.RowsKeepOutput : Prop :=
  ∀ n row, O.calls.row n = some row → n ∉ O.exits.outputCalls →
    ∀ i e u', row i (.done e u') → O.Output e.k' = O.Output i.k

/-- A signal that arrives keeps the output, the view of memory, footprints and synchronization locations, saved
registers and the invariant. -/
def OSContract.ArrivalsFramed : Prop :=
  ∀ k k', O.signals.arrive k k' → O.Output k' = O.Output k ∧
    (∀ va, O.space.region k' va = O.space.region k va) ∧
    (∀ u va, O.space.content k' u va = O.space.content k u va) ∧
    (∀ va, O.space.lazyFree k' va ↔ O.space.lazyFree k va) ∧
    (∀ tid va, O.threads.footprint k' tid va ↔ O.threads.footprint k tid va) ∧
    (∀ va, O.threads.syncLocs k' va ↔ O.threads.syncLocs k va) ∧
    (∀ tid, O.threads.saved k' tid = O.threads.saved k tid) ∧ (O.inv k → O.inv k')

/-- The kernel steps that are not calls keep the output. -/
def OSContract.StepsKeepOutput : Prop :=
  (∀ k tid r, O.Output (O.threads.save k tid r) = O.Output k) ∧
  (∀ k tid w, O.Output (O.threads.park k tid w) = O.Output k) ∧
  (∀ u k tid sig u' k', O.signals.deliver u k tid sig u' k' → O.Output k' = O.Output k) ∧
  (∀ u k tid u' k', O.faults.silent u k tid u' k' → O.Output k' = O.Output k) ∧
  (∀ ent k tid k', O.faults.resolve ent k tid k' → O.Output k' = O.Output k) ∧
  (∀ u k tid u' k', O.signals.sigreturn u k tid u' k' → O.Output k' = O.Output k) ∧
  (∀ k tid sig k', O.signals.dequeue k tid sig k' → O.Output k' = O.Output k)

structure OSContract.Laws : Prop where
  callsFramed : O.CallsFramed
  regionsFramed : O.RegionsFramed
  faultsByRegion : O.FaultsByRegion
  silentRseq : O.SilentRseq
  resumeKeys : O.ResumeKeys
  resumeShape : O.ResumeShape
  launchShape : O.LaunchShape
  resumesNamed : O.ResumesNamed
  footprintsDisjoint : O.FootprintsDisjoint
  parkFrame : O.ParkFrame
  launchOutputEmpty : O.LaunchOutputEmpty
  rowsKeepOutput : O.RowsKeepOutput
  stepsKeepOutput : O.StepsKeepOutput
  residencyFrame : O.ResidencyFrame
  kernelRegionsVvar : O.KernelRegionsVvar
  footprintsByCalls : O.FootprintsByCalls
  rowWritesDeclared : O.RowWritesDeclared
  rowReadsDeclared : O.RowReadsDeclared
  syncOfWords : O.SyncOfWords
  syncGhostFrame : O.SyncGhostFrame
  stepsKeepFootprints : O.StepsKeepFootprints
  footprintCallsDetermined : O.FootprintCallsDetermined
  invLaunch : O.InvLaunch
  invEvent : O.InvEvent
  invGhost : O.InvGhost
  invResidency : O.InvResidency
  arrivalsFramed : O.ArrivalsFramed

/-- An OS instance: a contract and its laws. -/
structure OSInstance where
  contract : OSContract
  laws : contract.Laws

end OSWitness.Contract
end
