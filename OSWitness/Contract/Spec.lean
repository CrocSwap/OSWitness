/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Row
public import OSWitness.Contract.Rseq
/-!
# The clause families C0-C8 and `OSContract` (DESIGN §5). Definitions only.

`K` is ghost state threaded through a run (D1541), owned by the contract; no field derives it
from, or chooses it for, a `State`. Every user-side quantity is a view of the `State`.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-! ## C0. Standing invariant at every EL0 resume -/

/-- The generic part of C0: EL0, AArch64, no single step. -/
def ResumeBase (s : State) : Prop :=
  s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧ s.regs.PSTATE.SS = 0#1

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

/-! ## C3. Faults and emulated instructions -/

inductive FaultClass where
  /-- Resumes at the same PC with the user side unchanged. -/
  | resolved
  /-- `MRS` of `MIDR_EL1` / `ID_AA64*`: the target register gets the sanitized value, PC + 4. -/
  | emulated
  /-- Generates the synchronous signal. -/
  | unresolved (sig : Signal)
  /-- Interrupt or preemption: silent; may migrate cores. -/
  | silent

/-- Phase A placeholder: `classify` and `emulatedValue` are free relations. TODO(C3-1, A-F1):
classification by region membership is the law `FaultsByRegion`; TODO(C3-2, A-F5): `MIDR` from the
CPU set and the sanitized `ID_AA64*` values are not yet stated. -/
structure FaultSpec (K Tid : Type) where
  classify : Entry → K → Tid → FaultClass → Prop
  /-- The value an emulated read gives; `MIDR` may be that of any core in the CPU set. -/
  emulatedValue : Entry → K → BitVec 64 → Prop
  /-- The kernel-state step of a resolved fault (residency only; see `ResolveKeepsOutput`). -/
  resolve : Entry → K → Tid → K → Prop
  /-- The effect of a silent event (interrupt, preemption, migration) on the user side and `K`. -/
  silent : UserSide → K → Tid → UserSide → K → Prop

/-! ## C4. Signals -/

structure Disposition where
  handler : BitVec 64
  flags : BitVec 64
  mask : BitVec 64
  restorer : BitVec 64

inductive DefaultAction where
  | terminate
  | core
  | ignore
  | stop
  | cont

/-- Phase A placeholder: `deliver` and `sigreturn` are free relations. TODO(C4, A-F4/A-F9): the
rt_sigframe layout, the forced-fault rule, the vDSO restorer, the mask and the rseq abort on
delivery. -/
structure SignalSpec (K Tid : Type) where
  action : K → Signal → Disposition
  blocked : K → Tid → Signal → Prop
  pending : K → Tid → Signal → Prop
  altStack : K → Tid → Option Buffer
  defaultAction : Signal → DefaultAction
  /-- Delivery at a return to user: the frame written and the handler entry. -/
  deliver : UserSide → K → Tid → Signal → UserSide → K → Prop
  /-- `rt_sigreturn`: restore from the frame, with the kernel's checks. -/
  sigreturn : UserSide → K → Tid → UserSide → K → Prop

/-! ## C5. Kernel-provided user code and data -/

/-- Phase A placeholder: `timeOK` and `kernelRegions` are free, and the image is not yet tied to
the mapping. TODO(C5, A-F2a/A-F4). -/
structure ProvidedCode (K : Type) where
  /-- The vDSO image, fixed per kernel build, and where it is mapped. -/
  vdsoImage : List (BitVec 8)
  vdsoBase : K → VA
  /-- Kernel-written, user read-only regions (vvar, rseq, ...). -/
  kernelRegions : K → List Buffer
  /-- The time contract on successive reads of the data pages. -/
  timeOK : UserSide → UserSide → Prop

/-! ## C6. Threads -/

/-- C6 (A-F7, D1548: disjoint-footprint peers). TODO(C6): clone3/futex/exit rows. -/
structure ThreadSpec (K Tid : Type) where
  threads : K → List Tid
  saved : K → Tid → Option UserRegs
  /-- The thread's pointer-authentication keys, fresh per exec (A-F3). -/
  pacKeys : K → Tid → PacKeys
  /-- `PR_{GET,SET}_TAGGED_ADDR_CTRL` state (A-F3). -/
  taggedAddrCtrl : K → Tid → BitVec 64
  /-- The registered rseq area, a named kernel-written region (A-F4, C5). -/
  rseq : K → Tid → Option RseqReg
  /-- Record thread `tid`'s user registers when it stops running (switch, park). -/
  save : K → Tid → UserRegs → K
  /-- Thread `tid` waits on a key: changes only the thread's wait state (`ParkFrame`). -/
  park : K → Tid → BitVec 64 → K
  /-- A-F7 (D1548): the thread's declared footprint (stack, TLS, private structures). Footprints of
  distinct threads are disjoint (`FootprintsDisjoint`). -/
  footprint : K → Tid → VA → Prop
  /-- A-F7 (D1548): the declared synchronization locations, outside every footprint. -/
  syncLocs : K → VA → Prop
  /-- A-F7c (D1558): ghost declare/retire. `declare k tid bs` moves `bs` from `tid`'s own
  footprint into `syncLocs`; `retire k tid bs` moves locations `tid` declared back into its
  footprint. Nothing else changes (`SyncGhostFrame`). -/
  declare : K → Tid → List Buffer → K
  retire : K → Tid → List Buffer → K
  /-- The thread that declared a synchronization location (none for launch-declared ones). -/
  declaredBy : K → VA → Option Tid
  /-- The calls that may change footprints (mmap, munmap, clone3). Synchronization locations
  change only by launch and the ghost steps.
  No other event changes them (`FootprintsByCalls`, `StepsKeepFootprints`). -/
  footprintCalls : List Nat

/-! ## C7. Launch -/

/-- Phase A placeholder: `init` is free beyond `LaunchShape` and `LaunchOutputEmpty`. TODO(C7,
A-F3/A-F8): the auxv content (`Linux.AuxvComplete`), the initial mappings and register content. -/
structure LaunchSpec (K Tid : Type) where
  /-- The state after `execve`, with the initial kernel state and thread. -/
  init : State → K → Tid → Prop
  /-- The complete auxiliary vector the kernel writes (A-F8), as (type, value) pairs. -/
  auxv : K → List (Nat × BitVec 64)
  /-- PSTATE.DIT and PSTATE.SSBS at launch (A-F3; a kernel-version field, DESIGN Q5). -/
  launchDit : BitVec 1
  launchSsbs : BitVec 1

/-! ## C8. Exits and observable output -/

structure ExitSpec (K : Type) where
  /-- External kills that can end the process at any point (A-F9): the OOM killer's SIGKILL,
  SIGXCPU and SIGXFSZ from rlimits. -/
  externalKill : K → Signal → Prop
  /-- Observable output (D1542): the ordered bytes written to stdout and stderr. -/
  stdout : K → List (BitVec 8)
  stderr : K → List (BitVec 8)
  /-- The call numbers that may append output (`write`, `writev`, ...): every other event keeps
  it (`Contract.event_output_kept`). -/
  outputCalls : List Nat

/-! ## The contract -/

structure OSContract where
  K : Type
  Tid : Type
  launch : LaunchSpec K Tid
  resumeInv : State → K → Tid → Prop
  space : AddrSpaceSpec K
  calls : CallTable K Tid
  faults : FaultSpec K Tid
  signals : SignalSpec K Tid
  provided : ProvidedCode K
  threads : ThreadSpec K Tid
  exits : ExitSpec K

end OSWitness.Contract
end
