/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
/-!
# `fstat(fd, statbuf)` (arm64 nr 80) and `newfstatat(dirfd, path, statbuf, flags)` (nr 79)

Both leave `K` unchanged. On success they return 0 and write exactly one `struct stat` (128 bytes
on arm64, asm-generic `stat.h`) at `statbuf`. The metadata bytes are opaque, since file
attributes are not modelled. `fstat` succeeds only on an open descriptor.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrFstat : Nat := 80
def nrNewfstatat : Nat := 79

/-- `sizeof(struct stat)` on arm64. -/
def statSize : Nat := 128

/-- The errors of `fstat`: every number, because of FUSE. -/
def fstatErrnos : List Nat := anyErrno

def newfstatatErrnos : List Nat := [ENOENT, EBADF, ENOMEM, EACCES, EFAULT, ENOTDIR, EINVAL,
  ENAMETOOLONG, ELOOP, EOVERFLOW, EIO, EPERM, ESRCH]

def fstatReads (_args : Fin 6 → BitVec 64) : List Buffer := []
def fstatWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, statSize⟩]

/-- A-F7b: the path, at most `PATH_MAX` bytes (over-approximate footprint). -/
def newfstatatReads (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, 4096⟩]
def newfstatatWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 2, statSize⟩]

/-- Success returns 0 and writes some `struct stat` at argument `buf`. -/
def statRow (buf : Fin 6) (errnos : List Nat) (ok : CallInput LinuxK Nat → Prop) :
    CallRow LinuxK Nat := fun i r =>
  keepRow (fun a => [⟨a buf, statSize⟩]) (fun i v => v = 0 ∧ ok i) errnos i r

def fstatRow : CallRow LinuxK Nat :=
  statRow 1 fstatErrnos fun i => (i.k.fds (fdArg (i.args 0))).isSome = true

def newfstatatRow : CallRow LinuxK Nat := statRow 2 newfstatatErrnos fun _ => True

end OSWitness.Linux
end
