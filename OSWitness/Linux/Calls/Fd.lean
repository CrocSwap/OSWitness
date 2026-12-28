/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Write
public import OSWitness.Linux.Calls.Unmodelled
public import OSWitness.Linux.Calls.Query
/-!
# Descriptor calls (lane B2, D1589)

`dup` (23), `pipe2` (59), `eventfd2` (19), `epoll_create1` (20), `epoll_ctl` (21),
`epoll_pwait` (22), `fcntl` (25), `ioctl` (29), `lseek` (62), `getdents64` (61), `readlinkat`
(78), `faccessat` (48), `getcwd` (17), `writev` (66), `shutdown` (210), `mlockall` (230).

New descriptors use the lowest free slots, starting at the given minimum for `fcntl`. A new kernel object (pipe,
eventfd, epoll) is fresh: no descriptor refers to it, it has no output, and it does not discard. Offsets, epoll
interest sets, file status flags, locks and socket state are omitted. Some calls still change `K`, for example
`mlockall` sets `mlockedAll`. `ioctl` is device-specific and gets the permissive row (`unmodelledRow true`: on a
terminal `TCXONC` can send one byte). The row for `epoll_pwait` holds for a null signal mask only: with a mask Linux
can deliver a signal that was blocked before the call, and the row leaves that out without looking at the mask.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def ESPIPE : Nat := 29
def ERANGE : Nat := 34
def ENOTSOCK : Nat := 88
def ENOTCONN : Nat := 107
def EDEADLK : Nat := 35
def ENOLCK : Nat := 37

/-- `j` is the lowest descriptor at or above `base` that is not open. -/
def LowestFreeFrom (k : LinuxK) (base j : Nat) : Prop :=
  base ≤ j ∧ k.fds j = none ∧ ∀ m, base ≤ m → m < j → k.fds m ≠ none

/-- Object `o` is new: no descriptor refers to it, it has no output and it does not discard. -/
def FreshObj (k : LinuxK) (o : Nat) : Prop :=
  (∀ j d, k.fds j = some d → d.obj ≠ o) ∧ k.written o = [] ∧ k.discards o = false

/-- `outRead`, which may also block or restart. -/
def opaqueKeep (buf len : Fin 6) (errnos : List Nat) : CallRow LinuxK Nat := fun i r =>
  outRead buf len errnos i r ∨
  (∃ key, r = .block key) ∨ (∃ kind u', r = .restart kind [] u')

/-! ## New descriptors -/

def nrDup : Nat := 23
def dupErrnos : List Nat := [EBADF, EMFILE, EBUSY, EINTR, ENOMEM]
def dupInstall (i : CallInput LinuxK Nat) (fd : BitVec 64) (k' : LinuxK) : Prop :=
  LowestFreeFrom i.k 0 fd.toNat ∧ ∃ d, i.k.fds (fdArg (i.args 0)) = some d ∧ k' = i.k.setFd fd.toNat d
def dupRow : CallRow LinuxK Nat := fun i r => fdCreate none dupInstall i r ∧ ErrIn dupErrnos r

/-- A new descriptor on a fresh object with both access bits (anon inode `O_RDWR`). -/
def anonInstall (i : CallInput LinuxK Nat) (fd : BitVec 64) (k' : LinuxK) : Prop :=
  LowestFreeFrom i.k 0 fd.toNat ∧ ∃ o, FreshObj i.k o ∧ k' = i.k.setFd fd.toNat ⟨o, true, true⟩

def nrEventfd2 : Nat := 19
def eventfd2Errnos : List Nat := [EINVAL, EMFILE, ENFILE, ENODEV, ENOMEM]
def eventfd2Row : CallRow LinuxK Nat := fun i r =>
  fdCreate none anonInstall i r ∧ ErrIn eventfd2Errnos r

def nrEpollCreate1 : Nat := 20
def epollCreate1Errnos : List Nat := [EINVAL, EMFILE, ENFILE, ENOMEM]
def epollCreate1Row : CallRow LinuxK Nat := fun i r =>
  fdCreate none anonInstall i r ∧ ErrIn epollCreate1Errnos r

/-- `pipe2(fds, flags)`: two lowest free descriptors on one fresh pipe, read end first; declares eight bytes at
`fds` without fixing their values. On error no descriptor is installed (`fd_install` comes after the copy). -/
def nrPipe2 : Nat := 59
def pipe2Errnos : List Nat := [EFAULT, EINVAL, EMFILE, ENFILE, ENOMEM]
def pipe2Writes (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 0, 8⟩]
def pipe2Row : CallRow LinuxK Nat := fun i r =>
  ∃ e u', r = .done e u' ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    (∀ b ∈ e.writes, b ∈ pipe2Writes i.args) ∧
    match e.ret with
    | .ok v => v = 0 ∧ e.writes = pipe2Writes i.args ∧
        ∃ rd wr o, LowestFreeFrom i.k 0 rd ∧ LowestFreeFrom (i.k.setFd rd ⟨o, true, false⟩) 0 wr ∧
          FreshObj i.k o ∧ e.k' = (i.k.setFd rd ⟨o, true, false⟩).setFd wr ⟨o, false, true⟩
    | .err n => n ∈ pipe2Errnos ∧ e.k' = i.k

/-! ## `fcntl` -/

def nrFcntl : Nat := 25
def fDupfd : Nat := 0
def fDupfdCloexec : Nat := 1030
def fcntlErrnos : List Nat := [EACCES, EAGAIN, EBADF, EBUSY, EFAULT, EINTR, EINVAL, EMFILE, ENOLCK,
  ENOTDIR, EPERM, EDEADLK, ESRCH, ENOMEM, EOVERFLOW]

/-- The command argument as `unsigned int`. -/
def fcntlCmd (args : Fin 6 → BitVec 64) : Nat := fdArg (args 1)

/-- Commands other than the two `F_DUPFD`s may read or write at most a `struct flock` (32 bytes on
arm64) at `arg` (`F_GETLK`, `F_OFD_GETLK`, `F_GETOWN_EX`, ...). -/
def fcntlBuffers (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 2, 32⟩]

/-- `F_DUPFD`/`F_DUPFD_CLOEXEC`: the lowest free slot from the low 32 bits of `arg`. Other commands keep `K` (status
flags, locks and owners are not modelled), may block (`F_SETLKW`) or restart. -/
def fcntlRow : CallRow LinuxK Nat := fun i r =>
  if fcntlCmd i.args = fDupfd ∨ fcntlCmd i.args = fDupfdCloexec then
    fdCreate none (fun i fd k' => LowestFreeFrom i.k (fdArg (i.args 2)) fd.toNat ∧
      ∃ d, i.k.fds (fdArg (i.args 0)) = some d ∧ k' = i.k.setFd fd.toNat d) i r ∧ ErrIn fcntlErrnos r
  else
    (∃ e u', r = .done e u' ∧ e.k' = i.k ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
      (∀ b ∈ e.writes, b ∈ fcntlBuffers i.args) ∧ ErrIn fcntlErrnos r) ∨
    (∃ key, r = .block key) ∨ (∃ kind u', r = .restart kind [] u')

/-! ## Other descriptor and memory calls -/

def nrIoctl : Nat := 29
def ioctlReads (args : Fin 6 → BitVec 64) : List Buffer := unmodelledReads args
def ioctlWrites (args : Fin 6 → BitVec 64) : List Buffer := unmodelledWrites args
/-- As a call without a model, and any new signals may be pending in the caller, because the drivers differ;
for example `SIGWINCH` after `TIOCSWINSZ` (drivers/tty/tty_io.c:2336, D4701). -/
def ioctlRow : CallRow LinuxK Nat := (unmodelledRow true).andThen fun i k k' =>
  ∃ mine shared, k' = withSig k { k.sig with
    pending := fun t => if t = i.tid then k.sig.pending t ||| mine else k.sig.pending t
    sharedPending := k.sig.sharedPending ||| shared }

def nrLseek : Nat := 62
/-- Offsets are omitted. Any success value or a listed error keeps `K`. -/
def lseekRow : CallRow LinuxK Nat := keepRow (fun _ => []) (fun _ _ => True)
  [EBADF, EINVAL, ENOMEM, ENXIO, EOVERFLOW, EPERM, ESPIPE, ESRCH]

def nrGetdents64 : Nat := 61
def getdents64Row : CallRow LinuxK Nat :=
  -- `SIGIO`, if the program has asked for notices about the directory (fs/readdir.c:110, D4701)
  -- every error number, because of FUSE
  (opaqueKeep 1 2 anyErrno).andThen
    (fun i k k' => ∃ k₁, SentThr k k₁ i.tid 29 ∧ SentProc k₁ k' 29)
def getdents64Writes (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, (args 2).toNat⟩]

def nrReadlinkat : Nat := 78
def readlinkatReads (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, 4096⟩]
def readlinkatWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 2, (args 3).toNat⟩]
def readlinkatRow : CallRow LinuxK Nat := opaqueKeep 2 3
  [EACCES, EBADF, EFAULT, EINVAL, EIO, ELOOP, ENAMETOOLONG, ENOENT, ENOMEM, ENOTDIR, EPERM, ESRCH]

def nrGetcwd : Nat := 17
def getcwdWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 0, (args 1).toNat⟩]
def getcwdRow : CallRow LinuxK Nat := opaqueKeep 0 1 [ERANGE, EFAULT, ENOENT, ENOMEM, ENAMETOOLONG]

def nrFaccessat : Nat := 48
def faccessatReads (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, 4096⟩]
def faccessatRow : CallRow LinuxK Nat := keepRow (fun _ => []) (fun _ v => v = 0)
  [EACCES, EBADF, EFAULT, EINVAL, EIO, ELOOP, ENAMETOOLONG, ENOENT, ENOMEM, ENOTDIR, EROFS, ETXTBSY,
   EPERM, ESRCH]

def nrEpollCtl : Nat := 21
/-- `struct epoll_event` on arm64 (not packed). -/
def epollEventSize : Nat := 16
def epollCtlReads (args : Fin 6 → BitVec 64) : List Buffer := outBuf (args 3) epollEventSize
def epollCtlRow : CallRow LinuxK Nat := keepRow (fun _ => []) (fun _ v => v = 0)
  [EBADF, EEXIST, EINVAL, ELOOP, ENOENT, ENOMEM, ENOSPC, EPERM, EFAULT]

def nrEpollPwait : Nat := 22
/-- Success returns `n ≤ maxevents`. Writes may cover the full event buffer or be absent. The temporary signal mask
is restored on return. A fault after a partial copy leaves stored bytes (F10). -/
def epollPwaitWrites (args : Fin 6 → BitVec 64) : List Buffer :=
  [⟨args 1, (args 2).toNat * epollEventSize⟩]
def epollPwaitReads (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 4, 8⟩]
def epollPwaitRow : CallRow LinuxK Nat := fun i r =>
  (∃ e u', r = .done e u' ∧ e.k' = i.k ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    (∀ b ∈ e.writes, b ∈ epollPwaitWrites i.args) ∧
    match e.ret with
    | .ok n => n.toNat ≤ (i.args 2).toNat
    | .err m => m ∈ [EBADF, EFAULT, EINTR, EINVAL]) ∨
  (∃ key, r = .block key) ∨ (∃ kind u', r = .restart kind [] u')

def nrShutdown : Nat := 210
/-- `shutdown` may leave `SIGIO` (29) pending in its caller, as `read` does (measured on GB10, D4701).
A netlink socket gives `EOPNOTSUPP` (net/core/sock.c:3539), an AppArmor profile can give `EACCES`
(security/apparmor/lib.c:458). -/
def shutdownRow : CallRow LinuxK Nat := CallRow.andThen (keepRow (fun _ => []) (fun _ v => v = 0)
  [EACCES, EBADF, EINVAL, ENOTCONN, ENOTSOCK, EOPNOTSUPP])
  (fun i k k' => ∃ k₁, SentThr k k₁ i.tid 29 ∧ SentProc k₁ k' 29)

def nrMlockall : Nat := 230
/-- `MCL_CURRENT | MCL_FUTURE` (include/uapi/asm-generic/mman-common.h: 1 | 2). -/
def mclCurrentFuture : Nat := 3
def mlockallErrnos : List Nat := [EINVAL, ENOMEM, EPERM, EAGAIN, EINTR]

/-- The kernel after a successful `mlockall(flags)`: `apply_mlockall_flags` (mm/mlock.c) first
clears `VM_LOCKED_MASK` from `mm->def_flags` and every VMA, then sets what `flags` (an `int`, the
low 32 bits of X0) asks for, so `mlockedAll` holds exactly when `flags = MCL_CURRENT|MCL_FUTURE`
(`MCL_ONFAULT` locks without populating: not `mlockedAll`). -/
def mlockallK (k : LinuxK) (a : BitVec 64) : LinuxK :=
  { k with mlockedAll := decide (fdArg a = mclCurrentFuture) }

/-- `mlockall`: success returns 0 and sets `mlockedAll` per `mlockallK` (D2103); pages it faults in are residency
changes the frame rule already allows. A failure (-ENOMEM, -EINTR, -EINVAL, -EPERM, mm/mlock.c:752-768; the row
allows EAGAIN, too) returns before `apply_mlockall_flags` and keeps the kernel. -/
def mlockallRow : CallRow LinuxK Nat := fun i r =>
  ∃ e u', r = .done e u' ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧ e.writes = [] ∧
    match e.ret with
    | .ok v => v = 0 ∧ e.k' = mlockallK i.k (i.args 0)
    | .err n => n ∈ mlockallErrnos ∧ e.k' = i.k

/-! ## `writev` -/

def nrWritev : Nat := 66
/-- The iovec array and the buffers it names depend on memory, so the declared reads are the
whole address space. -/
def writevReads (args : Fin 6 → BitVec 64) : List Buffer := unmodelledReads args

/-- Like `write`, but the appended bytes need not match the iovecs. The total count is opaque too, so `SIGPIPE` is
allowed with any count, not only with a short one. After an error any bytes may have been added, but not after
`EINTR` and `EAGAIN` (D4918). -/
def writevRow : CallRow LinuxK Nat := fun i r =>
  let fd := fdArg (i.args 0)
  (∃ e u', r = .done e u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    match e.ret with
    | .ok n =>
        ∃ d, i.k.fds fd = some d ∧ d.writable = true ∧
          if i.k.discards d.obj = true then e.k' = i.k else
          ∃ bytes : List (BitVec 8), bytes.length = n.toNat ∧
            ∃ k₀ k₁, k₀ = { i.k with written := fun o =>
              if o = d.obj then i.k.written o ++ bytes else i.k.written o } ∧
              SentThr k₀ k₁ i.tid sigPipe ∧ (∃ k₂, SentThr k₁ k₂ i.tid 29 ∧ SentProc k₂ e.k' 29)
    | .err errno => errno ∈ writeErrnos ∧ WriteErrPost i (fun _ => True) errno e.k') ∨
  (∃ key, r = .block key) ∨ (∃ kind u', r = .restart kind [] u')

end OSWitness.Linux
end
