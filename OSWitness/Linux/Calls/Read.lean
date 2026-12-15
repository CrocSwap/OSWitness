/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
/-!
# `read(fd, buf, count)` (arm64 nr 63)

The bytes read are opaque (the object's content is not modelled): on success the call returns
`n ≤ count` from a readable descriptor (`n = 0` is end of file) and writes exactly `[buf, buf+n)`.
It leaves `K` unchanged (file offsets are not modelled, A-F6) and edits no mapping. A blocking
read parks; an interrupted one restarts per C4.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrRead : Nat := 63

def readErrnos : List Nat := [EINTR, EIO, EBADF, EAGAIN, EFAULT, EISDIR, EINVAL]

/-- A-F7b: `read` reads no user memory. -/
def readReads (_args : Fin 6 → BitVec 64) : List Buffer := []

/-- `read` writes at most `count` bytes at `buf`. -/
def readWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, (args 2).toNat⟩]

def readRow : CallRow LinuxK Nat := fun i r =>
  (opaqueRead 1 2 (fun _ _ => False) i r ∧ ErrIn readErrnos r ∧
    ∀ e u' n, r = .done e u' → e.ret = .ok n →
      ∃ d, i.k.fds (fdArg (i.args 0)) = some d ∧ d.readable = true) ∨
  (∃ key, r = .block key) ∨ (∃ kind, r = .restart kind)

end OSWitness.Linux
end
