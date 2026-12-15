/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Spec
/-!
# Linux kernel ghost state (Phase A: the fields the `write` and `mmap` rows use)

`LinuxK` is ghost state (D1541): the contract threads it through a run; nothing reads it from a
`State`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- An open file description, by kernel object. -/
structure FileDesc where
  obj : Nat
  readable : Bool
  writable : Bool

structure LinuxK where
  fds : Nat → Option FileDesc
  /-- Bytes written so far to each object, in order (stdout and stderr are observable). -/
  written : Nat → List (BitVec 8)
  regions : VA → Option Region
  stored : VA → Option (BitVec 8)
  lazyFree : VA → Prop
  /-- The key each waiting thread waits on. -/
  waiting : Nat → Option (BitVec 64)
  /-- The start of the heap and the current program break (`mm->start_brk`, `mm->brk`; B1). -/
  startBrk : Nat
  brk : Nat
  /-- Recorded pages that are the stack's growth area, not yet a VMA (B1, re sve-c B3): the launch
  records the area below the stack down to its RLIMIT_STACK extent as private anonymous read-write
  pages marked here, so a fault there that `expand_stack` (mm/mmap.c) resolves is inside the region
  set (`FaultsByRegion`). A non-FIXED mmap may take such pages; munmap leaves them. -/
  stackReserve : VA → Prop
  /-- The objects fd 1 and fd 2 named at launch: their bytes are the observable output (C8, B5). -/
  stdoutObj : Nat
  stderrObj : Nat
  /-- The ids of the threads of the process (C6; clone with CLONE_THREAD adds one, B5). -/
  threads : List Nat
  /-- The auxiliary vector the kernel wrote at exec, as (type, value) pairs (A-F8, B5). -/
  auxv : List (Nat × BitVec 64)
  /-- Per thread: the registered rseq area, its length and signature (A-F4, B5). -/
  rseqReg : Nat → Option (VA × Nat × BitVec 32)
  /-- Per thread: `clear_child_tid` and the robust-list head (set_tid_address, set_robust_list;
  F8, B5). -/
  clearChildTid : Nat → Option VA
  robustList : Nat → Option VA
  /-- The process id (thread-group id) and the pending signals: shared by the process, and per
  thread (kernel/signal.c `shared_pending`, `pending`; B5 for kill/tgkill, read by B4). -/
  pid : Nat
  sigPendingProc : Nat → Prop
  sigPendingThr : Nat → Nat → Prop

/-- Thread `tid` waits on `key`: only `waiting` changes (R2). -/
def park (k : LinuxK) (tid : Nat) (key : BitVec 64) : LinuxK :=
  { k with waiting := fun t => if t = tid then some key else k.waiting t }

/-- C1 for Linux: the record is the VMA set; executable bytes are those of executable regions. -/
def space : AddrSpaceSpec LinuxK where
  region := LinuxK.regions
  execAllowed := fun k va => ∃ r, k.regions va = some r ∧ r.perms.exec = true
  stored := LinuxK.stored
  lazyFree := LinuxK.lazyFree
  setResidency := fun k st lz => { k with stored := st, lazyFree := lz }

/-- arm64 Linux errno values used by the Phase A rows. -/
def EPERM : Nat := 1
def ESRCH : Nat := 3
def EINTR : Nat := 4
def EIO : Nat := 5
def E2BIG : Nat := 7
def EBADF : Nat := 9
def EAGAIN : Nat := 11
def ENOMEM : Nat := 12
def EACCES : Nat := 13
def EFAULT : Nat := 14
def EBUSY : Nat := 16
def EEXIST : Nat := 17
def ENODEV : Nat := 19
def EINVAL : Nat := 22
def ETXTBSY : Nat := 26
def EFBIG : Nat := 27
def ENOSPC : Nat := 28
def EPIPE : Nat := 32
def ENOSYS : Nat := 38
def EOVERFLOW : Nat := 75
def EUSERS : Nat := 87
def EOPNOTSUPP : Nat := 95
def ETIMEDOUT : Nat := 110
def EDQUOT : Nat := 122

end OSWitness.Linux
end
