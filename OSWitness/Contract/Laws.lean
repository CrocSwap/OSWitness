/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Spec
/-!
# The contract's laws (DESIGN §5, §13). Definitions only: each is a Prop an OS instance proves.

Data (`OSContract`) and laws are separate. `OSInstance` pairs a contract with proofs of its laws.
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

/-- C0 at every resume. -/
def OSContract.ResumeShape : Prop :=
  ∀ s k tid, O.resumeInv s k tid → ResumeBase s

/-- The launch state: EL0 C0 shape, BTYPE clear, the launch DIT/SSBS, the thread's keys (A-F3). -/
def OSContract.LaunchShape : Prop :=
  ∀ s k tid, O.launch.init s k tid →
    ResumeBase s ∧ s.regs.PSTATE.BTYPE = 0#2 ∧ s.regs.PSTATE.DIT = O.launch.launchDit ∧
    s.regs.PSTATE.SSBS = O.launch.launchSsbs ∧ pacKeysOf s = O.threads.pacKeys k tid

/-- A resume names its thread, and that thread's C0 invariant holds at the resume state (A-F7). -/
def OSContract.ResumesNamed : Prop :=
  ∀ s k tid t tid' k', O.event s k tid (.resume t tid' k') → O.resumeInv t k' tid'

structure OSContract.Laws : Prop where
  callsFramed : O.CallsFramed
  regionsFramed : O.RegionsFramed
  faultsByRegion : O.FaultsByRegion
  silentRseq : O.SilentRseq
  resumeKeys : O.ResumeKeys
  resumeShape : O.ResumeShape
  launchShape : O.LaunchShape
  resumesNamed : O.ResumesNamed

/-- An OS instance: a contract and its laws. -/
structure OSInstance where
  contract : OSContract
  laws : contract.Laws

end OSWitness.Contract
end
