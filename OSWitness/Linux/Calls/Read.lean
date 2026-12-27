/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
public import OSWitness.Linux.Kill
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

/-- The errors of `read`. On a socket also `ECONNRESET` 104, `ENOTCONN` 107 and `ECONNREFUSED` 111, on a timerfd
`ECANCELED` 125, on a descriptor of `fsopen` `ENODATA` 61 and `EMSGSIZE` 90, on a pipe with a watch queue `ENOBUFS` 105,
on a file in /proc of a process that is gone `ESRCH` 3, or of one that is no longer dumpable `EPERM` 1.
On a terminal with the line discipline `N_NULL` `EOPNOTSUPP` (drivers/tty/n_null.c:16, measured on GB10, D4701). -/
def readErrnos : List Nat := [EPERM, ESRCH, EINTR, EIO, EBADF, EAGAIN, ENOMEM, EFAULT, EISDIR, EINVAL, 61, EOVERFLOW, 90,
  EOPNOTSUPP, 104, 105, 107, 111, 125]

/-- A-F7b: `read` reads no user memory. -/
def readReads (_args : Fin 6 → BitVec 64) : List Buffer := []

/-- `read` writes at most `count` bytes at `buf`. -/
def readWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, (args 2).toNat⟩]

/-- A completed `read` may leave `SIGIO` (29) pending in its caller, if the caller also owns the other end
and that end has `O_ASYNC`, or if it has asked for notices about the file or its directory (measured on GB10,
D4701). `Arrived` covers a signal chosen with `F_SETSIG`. -/
def readRow : CallRow LinuxK Nat := CallRow.andThen (fun i r =>
  (outRead 1 2 readErrnos i r ∧
    ∀ e u' n, r = .done e u' → e.ret = .ok n →
      ∃ d, i.k.fds (fdArg (i.args 0)) = some d ∧ d.readable = true) ∨
  (∃ key, r = .block key) ∨ (∃ kind u', r = .restart kind [] u'))
  (fun i k k' => ∃ k₁, SentThr k k₁ i.tid 29 ∧ SentProc k₁ k' 29)

end OSWitness.Linux
end
