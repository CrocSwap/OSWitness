/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Row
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

structure AddrSpaceSpec (K : Type) where
  region : K → VA → Option Region
  /-- C1 exec integrity: the bytes EL0 may execute (loaded segments, vDSO, call-made pages). -/
  execAllowed : K → VA → Prop
  /-- C1 residency: the bytes of recorded pages that are not resident (never faulted in, swapped
  out, migrating). A resolved fault restores exactly these bytes. -/
  stored : K → VA → Option (BitVec 8)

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

structure FaultSpec (K Tid : Type) where
  classify : Entry → K → Tid → FaultClass → Prop
  /-- The value an emulated read gives; `MIDR` may be that of any core in the CPU set. -/
  emulatedValue : Entry → K → BitVec 64 → Prop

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

structure ProvidedCode (K : Type) where
  /-- The vDSO image, fixed per kernel build, and where it is mapped. -/
  vdsoImage : List (BitVec 8)
  vdsoBase : K → VA
  /-- Kernel-written, user read-only regions (vvar, rseq, ...). -/
  kernelRegions : K → List Buffer
  /-- The time contract on successive reads of the data pages. -/
  timeOK : UserSide → UserSide → Prop

/-! ## C6. Threads -/

structure ThreadSpec (K Tid : Type) where
  threads : K → List Tid
  saved : K → Tid → Option UserRegs
  /-- Parked: blocked in a kernel wait; runs no user code and writes no user memory. -/
  parked : K → Tid → Prop
  /-- Memory other threads may write (rely-guarantee). -/
  shared : K → VA → Prop

/-! ## C7. Launch -/

structure LaunchSpec (K Tid : Type) where
  /-- The state after `execve`, with the initial kernel state and thread. -/
  init : State → K → Tid → Prop

/-! ## C8. Exits and observable output -/

structure ExitSpec (K : Type) where
  /-- Observable output (D1542): the ordered bytes written to stdout and stderr. -/
  stdout : K → List (BitVec 8)
  stderr : K → List (BitVec 8)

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
  /-- The whole kernel event from the entry state, classified by its `Entry`. -/
  event : State → K → Tid → EventOutcome K → Prop

end OSWitness.Contract
end
