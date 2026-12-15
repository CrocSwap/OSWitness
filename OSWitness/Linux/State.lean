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
  /-- Installed seccomp filter programs, newest first; each instruction is one 8-byte
  `struct sock_filter` read little-endian. The call table's seccomp decision evaluates them
  (B6). -/
  seccompFilters : List (List Nat)
  /-- `SECCOMP_MODE_STRICT` is on. -/
  seccompStrict : Bool
  /-- The start of the heap and the current program break (`mm->start_brk`, `mm->brk`; B1). -/
  startBrk : Nat
  brk : Nat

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
def EINTR : Nat := 4
def EIO : Nat := 5
def EBADF : Nat := 9
def EAGAIN : Nat := 11
def ENOMEM : Nat := 12
def EACCES : Nat := 13
def EFAULT : Nat := 14
def EEXIST : Nat := 17
def ENODEV : Nat := 19
def EINVAL : Nat := 22
def ETXTBSY : Nat := 26
def EFBIG : Nat := 27
def ENOSPC : Nat := 28
def EPIPE : Nat := 32
def EOVERFLOW : Nat := 75
def EOPNOTSUPP : Nat := 95
def EDQUOT : Nat := 122
/-! Lane B2 (D1589): further asm-generic errno values used by the I/O rows. -/
def ENOENT : Nat := 2
def ENXIO : Nat := 6
def EBUSY : Nat := 16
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
