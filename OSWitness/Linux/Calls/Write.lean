/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
/-!
# `write(fd, buf, count)` (arm64 nr 64)

On success the call returns `n ≤ count` (positive when `count > 0`), appends the first `n` bytes
the process owns at `buf` to the object's stream, and writes no user memory or mapping. Errors
leave `K` unchanged except `EPIPE`, which also raises `SIGPIPE` (C4, a later row). A blocking
write parks; an interrupted one restarts per C4.

F2 (D1589): an object that `discards` (`/dev/null`, `/dev/zero`) returns `min count MAX_RW_COUNT`,
reads no byte of `buf` and appends nothing. F3: an unconnected datagram socket fails with
`EDESTADDRREQ`. The descriptor is the low 32 bits of X0 (`unsigned int fd`).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrWrite : Nat := 64

def writeErrnos : List Nat := [EPERM, EINTR, EIO, EBADF, EAGAIN, EFAULT, EINVAL, EFBIG, ENOSPC,
  EPIPE, EDESTADDRREQ, EDQUOT]

/-- A-F7b: `write` reads at most `count` bytes at `buf` and writes no user memory. This is an
over-approximate footprint: a `discards` object reads none (F2), and `readsOf` sees only the
arguments. -/
def writeReads (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, (args 2).toNat⟩]

def writeRow : CallRow LinuxK Nat := fun i r =>
  let fd := fdArg (i.args 0)
  let buf := i.args 1
  let count := (i.args 2).toNat
  (∃ e u', r = .done e u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    match e.ret with
    | .ok n =>
        ∃ d, i.k.fds fd = some d ∧ d.writable = true ∧ n.toNat ≤ count ∧
          (0 < count → 0 < n.toNat) ∧
          if i.k.discards d.obj = true then n.toNat = min count maxRwCount ∧ e.k' = i.k else
          ∃ bytes : List (BitVec 8), bytes.length = n.toNat ∧
            (∀ j (h : j < bytes.length),
              space.content i.k i.user (buf + BitVec.ofNat 64 j) = some bytes[j]) ∧
            e.k' = { i.k with written := fun o =>
              if o = d.obj then i.k.written o ++ bytes else i.k.written o }
    | .err errno => errno ∈ writeErrnos ∧ (errno ≠ EPIPE → e.k' = i.k) ∧
        e.k'.fds = i.k.fds ∧ e.k'.written = i.k.written ∧ e.k'.regions = i.k.regions ∧
        e.k'.stored = i.k.stored) ∨
  (∃ key, r = .block key) ∨ (∃ kind, r = .restart kind [] i.user)

end OSWitness.Linux
end
