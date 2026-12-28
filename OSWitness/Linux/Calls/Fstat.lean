/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
/-!
# `fstat(fd, statbuf)` (arm64 nr 80) and `newfstatat(dirfd, path, statbuf, flags)` (nr 79)

Both leave `K` unchanged. Success returns 0 and declares one 128-byte buffer at `statbuf`. The metadata bytes are
opaque, since file attributes are not modelled. `fstat` succeeds only on an open descriptor.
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

/-- The errors of `newfstatat`: every number, because of FUSE. -/
def newfstatatErrnos : List Nat := anyErrno

def fstatReads (_args : Fin 6 → BitVec 64) : List Buffer := []
def fstatWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, statSize⟩]

/-- A-F7b: the path, at most `PATH_MAX` bytes (over-approximate footprint). -/
def newfstatatReads (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, 4096⟩]
def newfstatatWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 2, statSize⟩]

/-- Success returns 0 and declares a `struct stat` buffer at argument `buf`. -/
def statRow (buf : Fin 6) (errnos : List Nat) (ok : CallInput LinuxK Nat → Prop) :
    CallRow LinuxK Nat := fun i r =>
  keepRow (fun a => [⟨a buf, statSize⟩]) (fun i v => v = 0 ∧ ok i) errnos i r

def fstatRow : CallRow LinuxK Nat :=
  statRow 1 fstatErrnos fun i => (i.k.fds (fdArg (i.args 0))).isSome = true

/-- May also block or restart: a file system such as FUSE can let the caller wait while it looks up the path. -/
def newfstatatRow : CallRow LinuxK Nat :=
  keepWait (fun a => [⟨a 2, statSize⟩]) (fun _ v => v = 0) newfstatatErrnos

end OSWitness.Linux
end
