/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.SigState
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

/-- Real, effective and saved id, and the id that Linux uses for files (`uid`, `euid`, `suid`, `fsuid` in
`struct cred`, include/linux/cred.h; the same for groups). -/
structure IdSet where
  real : BitVec 32
  eff : BitVec 32
  saved : BitVec 32
  fs : BitVec 32

/-- The user ids, the group ids and the further groups of a thread. -/
structure Ids where
  user : IdSet
  group : IdSet
  groups : List (BitVec 32)

/-- An open file description, by kernel object. -/
structure FileDesc where
  obj : Nat
  readable : Bool
  writable : Bool

structure LinuxK where
  fds : Nat → Option FileDesc
  /-- Bytes written so far to each object, in order (stdout and stderr are observable). -/
  written : Nat → List (BitVec 8)
  /-- The recorded mappings. The record is meant under every top byte: Linux sets TBI0, so a page that
  is recorded at an address must be recorded in the same way at its 255 tagged addresses. No rule states
  this condition. The rows for `mmap`, `munmap`, `mprotect`, `brk`, `mremap` and `madvise` need it, and
  with a record of the plain addresses only, no `mprotect` of a page fits its row. The same holds for
  `stored`, `lazyFree` and `stackReserve` (D4701). -/
  regions : VA → Option Region
  /-- Content kept outside the user's mapping. Meant under every top byte, see `regions`. -/
  stored : VA → Option (BitVec 8)
  /-- Pages given to `MADV_FREE`. Meant under every top byte, see `regions`. -/
  lazyFree : VA → Prop
  /-- The key each waiting thread waits on. -/
  waiting : Nat → Option (BitVec 64)
  /-- Objects whose write handler discards the data without reading the buffer (`/dev/null`,
  `/dev/zero`: drivers/char/mem.c `write_null`; ledger F2). -/
  discards : Nat → Bool
  /-- The thread group id (`getpid`). -/
  tgid : Nat
  /-- The process's resource limits, (soft, hard) per resource (`prlimit64`; `signal->rlim`). -/
  rlimits : Nat → Nat × Nat
  /-- `PR_SET_DUMPABLE` state (`mm->flags` dumpable bits; core dumps and ptrace access). -/
  dumpable : Bool
  /-- `task->no_new_privs` (`PR_SET_NO_NEW_PRIVS`; sticky). -/
  noNewPrivs : Bool
  /-- The last successful `mlockall` had flags `MCL_CURRENT|MCL_FUTURE` (D2103): `mm->def_flags`
  has `VM_LOCKED` and `apply_mlockall_flags` (mm/mlock.c:706) set it on every VMA that
  `mlock_fixup` accepts (it skips secretmem and VMAs without `vma_supports_mlock`, :474-480, and
  the caller ignores its errors, :738), then `mm_populate` ran (:771). A record of the call, not
  per-VMA lock state. Set by `mlockallRow`; a successful `mlockall` with any other flags clears
  it (conservative after `MCL_FUTURE` alone, which keeps the VMAs' bits, :719-720). `munlock`,
  `munlockall` and `mlock2` may clear it (`uncoveredRow`, D4769). It is not a residency fact: no consumer may derive `ResidentX` or page residency from it
  (`mm_populate` failure is ignored, and compaction may migrate mlocked pages); residency stays on
  the D-SEALRES / D-R1-* evidence (burn-3 review of D2103). -/
  mlockedAll : Bool
  /-- Installed seccomp filter programs, newest first; each instruction is one 8-byte
  `struct sock_filter` read little-endian. The call table's seccomp decision evaluates them
  (B6). -/
  seccompFilters : List (List Nat)
  /-- `SECCOMP_MODE_STRICT` is on. -/
  seccompStrict : Bool
  /-- The start of the heap and the current program break (`mm->start_brk`, `mm->brk`; B1). -/
  startBrk : Nat
  brk : Nat
  /-- Recorded pages that are the stack's growth area, not yet a VMA (B1, re sve-c B3): the launch
  records the area below the stack down to its RLIMIT_STACK extent as private anonymous read-write
  pages marked here, so a fault there that `expand_stack` (mm/mmap.c) resolves is inside the region
  set (`FaultsByRegion`). A non-FIXED mmap may take such pages; munmap leaves them.
  Can still hold pages that the stack has grown into: a call that writes to the stack lets it grow, and no
  row says so (D4701).
  Meant under every top byte, see `regions`. -/
  stackReserve : VA → Prop
  /-- The objects fd 1 and fd 2 named at launch: their bytes are the observable output (C8, B5). -/
  stdoutObj : Nat
  stderrObj : Nat
  /-- The ids of the threads of the process (C6; clone with CLONE_THREAD adds one, B5). -/
  threads : List Nat
  /-- Signal actions, masks, pending sets and alternate stacks (C4, B4). -/
  sig : SigState
  /-- The auxiliary vector the kernel wrote at exec, as (type, value) pairs (A-F8, B5). -/
  auxv : List (Nat × BitVec 64)
  /-- Per thread: the registered rseq area, its length and signature (A-F4, B5). -/
  rseqReg : Nat → Option (VA × Nat × BitVec 32)
  /-- Per thread: `clear_child_tid` and the robust-list head (set_tid_address, set_robust_list;
  F8, B5). -/
  clearChildTid : Nat → Option VA
  robustList : Nat → Option VA
  /-- The process id (thread-group id, `task_tgid_vnr`; B5 for kill/tgkill). -/
  pid : Nat
  /-- The ids of child processes not yet reaped (clone without `CLONE_THREAD` adds one, wait4 and
  waitid remove one; B5). -/
  children : List Nat
  /-- C6 (B5): each thread's saved user registers, pointer-authentication keys and tagged-address
  control. -/
  saved : Nat → Option UserRegs
  pacKeys : Nat → PacKeys
  taggedAddrCtrl : Nat → BitVec 64
  /-- A-F7 ghost (B5): the thread owning each location, the synchronization set, and who declared
  each synchronization location. -/
  owner : VA → Option Nat
  syncSet : VA → Prop
  declaredBy : VA → Option Nat
  /-- Per thread: its user and group ids as it sees them, or `none` if we don't know them. `Calls/Ids.lean` has the
  calls. -/
  ids : Nat → Option Ids := fun _ => none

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
def ECHILD : Nat := 10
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
/-! Lane B2 (D1589): further asm-generic errno values used by the I/O rows. -/
def ENOENT : Nat := 2
def ENXIO : Nat := 6
def ENOTDIR : Nat := 20
def EISDIR : Nat := 21
def ENFILE : Nat := 23
def EMFILE : Nat := 24
def EROFS : Nat := 30
def ENAMETOOLONG : Nat := 36
def ELOOP : Nat := 40
def EDESTADDRREQ : Nat := 89

end OSWitness.Linux
end
