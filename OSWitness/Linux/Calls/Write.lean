/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
public import OSWitness.Linux.Kill
/-!
# `write(fd, buf, count)` (arm64 nr 64)

On success the call returns `n ≤ count` (positive when `count > 0`), appends the first `n` bytes
the process owns at `buf` to the object's stream, and writes no user memory or mapping. Errors
leave `K` unchanged except for signals (below). A blocking
write parks; an interrupted one restarts per C4.

A call can leave signals pending in its caller (D4701):
* `SIGPIPE` with `EPIPE`, and with a short count: if the last reader of a pipe closes after a part was
  written, Linux raises the signal and returns the count so far (fs/pipe.c:501-507);
* `SIGXFSZ` (25) with `EFBIG` at the file-size limit (fs/read_write.c:1719);
* `SIGIO` (29) with any count or error, for the thread or the process, if the caller is also the owner of the other
  end and that end has `O_ASYNC` (fs/pipe.c:597, measured on GB10). A signal chosen with `F_SETSIG` is not covered.

Not covered: a named pipe whose time can't be updated after the write. Linux then returns that error
although the bytes are in the pipe (fs/pipe.c:603-617).

F2 (D1589): an object that `discards` (`/dev/null`, `/dev/zero`) returns `min count MAX_RW_COUNT`,
reads no byte of `buf` and appends nothing. F3: an unconnected datagram socket fails with
`EDESTADDRREQ`. The descriptor is the low 32 bits of X0 (`unsigned int fd`).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrWrite : Nat := 64

/-- `SIGPIPE`: `pipe_write` and the socket send path raise it on the caller with
`send_sig(SIGPIPE, current, 0)` when `EPIPE` is returned (fs/pipe.c, net/core/stream.c). -/
def sigPipe : Nat := 13

/-- The kernel state after a failed write: only signals of the caller may be new, `SIGPIPE` with `EPIPE`,
`SIGXFSZ` (25) with `EFBIG` and `SIGIO` (29) with any error. `SentThr` and `SentProc` allow that nothing
is sent. -/
def WriteErrPost (i : CallInput LinuxK Nat) (errno : Nat) (k' : LinuxK) : Prop :=
  ∃ k₁, (k₁ = i.k ∨ (errno = EPIPE ∧ SentThr i.k k₁ i.tid sigPipe) ∨
      (errno = EFBIG ∧ SentThr i.k k₁ i.tid 25)) ∧
    (∃ k₂, SentThr k₁ k₂ i.tid 29 ∧ SentProc k₂ k' 29)

theorem SentThr.sig {k k' : LinuxK} {tid n : Nat} (h : SentThr k k' tid n) : ∃ σ, k' = withSig k σ :=
  h.elim (fun h => ⟨k.sig, h⟩) fun h => ⟨_, h⟩

theorem SentProc.sig {k k' : LinuxK} {n : Nat} (h : SentProc k k' n) : ∃ σ, k' = withSig k σ :=
  h.elim (fun h => ⟨k.sig, h⟩) fun h => ⟨_, h⟩

/-- Signals sent one after the other change the signal state only. -/
theorem sent_sig {k₀ k₁ k' : LinuxK} {t n m : Nat} (h₁ : SentThr k₀ k₁ t n)
    (h₂ : ∃ k₂, SentThr k₁ k₂ t m ∧ SentProc k₂ k' m) : ∃ σ, k' = withSig k₀ σ := by
  obtain ⟨σ, rfl⟩ := h₁.sig
  obtain ⟨k₂, a, b⟩ := h₂
  obtain ⟨τ, rfl⟩ := a.sig
  obtain ⟨υ, rfl⟩ := b.sig
  exact ⟨υ, rfl⟩

theorem WriteErrPost.sig {i : CallInput LinuxK Nat} {n : Nat} {k' : LinuxK} (h : WriteErrPost i n k') :
    ∃ σ, k' = withSig i.k σ := by
  obtain ⟨k₁, h₁, h₂⟩ := h
  rcases h₁ with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact sent_sig (n := 0) (Or.inl h) h₂
  · exact sent_sig h h₂
  · exact sent_sig h h₂

/-- The errors of `write`. For a pipe: `ENOMEM` (fs/pipe.c:515-519), and `EXDEV` = 18 if it has a watch
queue (fs/pipe.c:451-452). For a socket: `EMSGSIZE` 90, `ECONNRESET` 104, `ENOBUFS` 105, `ENOTCONN` 107 and
`ECONNREFUSED` 111. `EROFS`: ext4 gives it after an error that made the file system read-only
(fs/ext4/ext4.h:2333-2334, fs/ext4/file.c:695, D4701). -/
def writeErrnos : List Nat := [EPERM, EINTR, EIO, EBADF, EAGAIN, EFAULT, EINVAL, EFBIG, ENOSPC,
  EPIPE, EDESTADDRREQ, EDQUOT, ENOMEM, EROFS, 18, 90, 104, 105, 107, 111]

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
            ∃ k₀ k₁, k₀ = { i.k with written := fun o =>
              if o = d.obj then i.k.written o ++ bytes else i.k.written o } ∧
              (k₁ = k₀ ∨ (n.toNat < count ∧ SentThr k₀ k₁ i.tid sigPipe)) ∧
              (∃ k₂, SentThr k₁ k₂ i.tid 29 ∧ SentProc k₂ e.k' 29)
    | .err errno => errno ∈ writeErrnos ∧ WriteErrPost i errno e.k') ∨
  (∃ key, r = .block key) ∨ (∃ kind u', r = .restart kind [] u')

end OSWitness.Linux
end
