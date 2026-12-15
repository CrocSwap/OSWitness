/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
/-!
# `close(fd)` (arm64 nr 57)

Success returns 0 and removes the descriptor. `EBADF` means the descriptor was not open, and `K`
is unchanged. A flush error (`EINTR`, `EIO`, `ENOSPC`, `EDQUOT`) is reported after the
descriptor is already removed, so `K` changes as on success. `close` never restarts: the kernel
turns `ERESTARTSYS` into `EINTR`. It writes no user memory and edits no mapping.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrClose : Nat := 57

/-- Errors reported after the descriptor is released. -/
def closeFlushErrnos : List Nat := [EINTR, EIO, ENOSPC, EDQUOT]

def closeErrnos : List Nat := EBADF :: closeFlushErrnos

def closeReads (_args : Fin 6 → BitVec 64) : List Buffer := []

def closeRow : CallRow LinuxK Nat := fun i r =>
  let fd := fdArg (i.args 0)
  ∃ e u', r = .done e u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    match e.ret with
    | .ok v => v = 0 ∧ (i.k.fds fd).isSome = true ∧ e.k' = i.k.dropFd fd
    | .err n => (n = EBADF ∧ i.k.fds fd = none ∧ e.k' = i.k) ∨
        (n ∈ closeFlushErrnos ∧ (i.k.fds fd).isSome = true ∧ e.k' = i.k.dropFd fd)

end OSWitness.Linux
end
