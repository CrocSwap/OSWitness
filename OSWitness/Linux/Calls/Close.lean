/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
public import OSWitness.Linux.Kill
/-!
# `close(fd)` (arm64 nr 57)

Success returns 0 and removes the descriptor. If the descriptor was not open, the error is `EBADF`. `K` then stays
as it is, but for `SIGIO`, which every result may leave pending. A flush error (for example `EINTR`, `EIO`,
`ENOSPC`, `EDQUOT`) is reported after the descriptor is already removed, so `K` changes as on success. `close` never
restarts: the kernel turns `ERESTARTSYS` into `EINTR`. It writes no user memory and edits no mapping.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrClose : Nat := 57

/-- Errors reported after the descriptor is released: every number, because of FUSE. -/
def closeFlushErrnos : List Nat := anyErrno

/-- The errors of `close`. -/
def closeErrnos : List Nat := anyErrno

def closeReads (_args : Fin 6 → BitVec 64) : List Buffer := []

/-- `close` may leave `SIGIO` (29) pending in its caller, as `read` does (measured on GB10, D4701). -/
def closeRow : CallRow LinuxK Nat := CallRow.andThen (fun i r =>
  let fd := fdArg (i.args 0)
  ∃ e u', r = .done e u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    match e.ret with
    | .ok v => v = 0 ∧ (i.k.fds fd).isSome = true ∧ e.k' = i.k.dropFd fd
    | .err n => (n = EBADF ∧ i.k.fds fd = none ∧ e.k' = i.k) ∨
        (n ∈ closeFlushErrnos ∧ (i.k.fds fd).isSome = true ∧ e.k' = i.k.dropFd fd))
  (fun i k k' => ∃ k₁, SentThr k k₁ i.tid 29 ∧ SentProc k₁ k' 29)

end OSWitness.Linux
end
