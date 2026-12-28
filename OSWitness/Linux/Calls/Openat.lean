/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
public import OSWitness.Linux.Kill
/-!
# `openat(dirfd, path, flags, mode)` (arm64 nr 56)

On success it returns the lowest descriptor that is not open (`alloc_fd` starts at 0) and binds it to a description.
Read and write access come from `O_ACCMODE`: an `O_PATH` descriptor, or access mode 3, allows neither. The kernel
object is not constrained, since it may be an existing file. An error may still leave `SIGIO` pending. Opening a
FIFO may block, and an interrupted open restarts per C4. It writes no user memory and edits no mapping.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrOpenat : Nat := 56

def openatErrnos : List Nat := [EPERM, ENOENT, ESRCH, EINTR, EIO, ENXIO, EAGAIN, ENOMEM, EACCES, EFAULT,
  EBUSY, EEXIST, ENODEV, ENOTDIR, EISDIR, EINVAL, ENFILE, EMFILE, ETXTBSY, EFBIG, ENOSPC, EROFS,
  ENAMETOOLONG, ELOOP, EOVERFLOW, EOPNOTSUPP, EDQUOT, EBADF]

/-- `O_PATH` on arm64 (asm-generic fcntl.h: `010000000`). -/
def oPath : Nat := 0x200000

/-- The low 32 bits of `flags` as a natural number. -/
def openFlags (args : Fin 6 → BitVec 64) : Nat := ((args 2).setWidth 32).toNat

def openReadable (flags : Nat) : Bool :=
  !(flags &&& oPath != 0) && (flags % 4 == 0 || flags % 4 == 2)

def openWritable (flags : Nat) : Bool :=
  !(flags &&& oPath != 0) && (flags % 4 == 1 || flags % 4 == 2)

/-- A-F7b: `openat` reads the path, at most `PATH_MAX` (4096) bytes (`getname` copies up to the
NUL; over-approximate footprint). -/
def openatReads (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, 4096⟩]

/-- The new descriptor is the lowest one not open, bound to a description with the requested
access, and nothing else in `K` changes. -/
def openatInstall (i : CallInput LinuxK Nat) (fd : BitVec 64) (k' : LinuxK) : Prop :=
  let j := fd.toNat
  i.k.fds j = none ∧ (∀ m, m < j → i.k.fds m ≠ none) ∧
    ∃ d : FileDesc, d.readable = openReadable (openFlags i.args) ∧
      d.writable = openWritable (openFlags i.args) ∧ k' = i.k.setFd j d

/-- Not covered: `O_TRUNC` empties an output file, and here the output stays as it was (D4701). -/
def openatRow : CallRow LinuxK Nat := CallRow.andThen (fun i r =>
  (fdCreate none openatInstall i r ∧ ErrIn openatErrnos r) ∨
  (∃ key, r = .block key) ∨ (∃ kind u', r = .restart kind [] u'))
  -- `SIGIO`, if the program has asked for notices about the file or its directory (fs/open.c:1088, D4701)
  (fun i k k' => ∃ k₁, SentThr k k₁ i.tid 29 ∧ SentProc k₁ k' 29)

end OSWitness.Linux
end
