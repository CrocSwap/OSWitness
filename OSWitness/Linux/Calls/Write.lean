/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
public import OSWitness.Linux.Kill
/-!
# `write(fd, buf, count)` (arm64 nr 64)

Success returns `n ≤ count` (positive for positive `count`) and declares no writes or map edits. Unless the object
discards data, the row appends the first `n` bytes at `buf` to its stream. A blocking write parks; an interrupted
one restarts per C4.

After `EINTR` and `EAGAIN` the output is as before. After any other error it is as before, or a first part of the buffer
has been added (D4918): with `O_SYNC` or `O_DSYNC` Linux returns `EIO` although the bytes are in the file
(include/linux/fs.h:2653-2660, fs/ext4/file.c:306), and a named pipe can return an error after the write if its time
can't be updated (fs/pipe.c:603-617). Not covered: files on FUSE or on some network file systems, where bytes can be in the
file after `EINTR` and `EAGAIN`, too; and `O_DIRECT`, where a later part can be in the file without an earlier one
(fs/iomap/direct-io.c:174-177, 267-274). Linux doesn't move the file position after an error (fs/read_write.c:741), so
without `O_APPEND` a second write goes over the same place. The record has no positions and adds the bytes a second time.

A call can leave signals pending in its caller (D4701):
* `SIGPIPE` with `EPIPE`, and with a short count: if the last reader of a pipe closes after a part was
  written, Linux raises the signal and returns the count so far (fs/pipe.c:501-507);
* `SIGXFSZ` (25) with `EFBIG` at the file-size limit (fs/read_write.c:1719);
* `SIGIO` (29) with any count or error, for the thread or the process, if the caller is also the owner of the other
  end and that end has `O_ASYNC` (fs/pipe.c:597, measured on GB10). `Arrived` covers one chosen with `F_SETSIG`.

F2 (D1589): an object that `discards` (`/dev/null`, `/dev/zero`) returns `min count MAX_RW_COUNT`, reads no byte of
`buf` and appends nothing. F3: an unconnected datagram socket fails with `EDESTADDRREQ`; the rule allows this error
for every object. The descriptor is the low 32 bits of X0 (`unsigned int fd`).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrWrite : Nat := 64

/-- `SIGPIPE`: `pipe_write` and the socket send path raise it on the caller with
`send_sig(SIGPIPE, current, 0)` when `EPIPE` is returned (fs/pipe.c, net/core/stream.c). -/
def sigPipe : Nat := 13

/-- The kernel state after a failed write. The output is as before, or bytes with `part` have been added to it, but not
after `EINTR` and `EAGAIN`. Signals of the caller may be new, too: `SIGPIPE` with `EPIPE`, `SIGXFSZ` (25) with `EFBIG` and
`SIGIO` (29) with any error. `SentThr` and `SentProc` allow that nothing is sent. -/
def WriteErrPost (i : CallInput LinuxK Nat) (part : List (BitVec 8) → Prop) (errno : Nat) (k' : LinuxK) : Prop :=
  ∃ k₀ k₁, (k₀ = i.k ∨ (errno ≠ EINTR ∧ errno ≠ EAGAIN ∧ ∃ d bytes, i.k.fds (fdArg (i.args 0)) = some d ∧
        d.writable = true ∧ i.k.discards d.obj = false ∧ part bytes ∧
        k₀ = { i.k with written := fun o => if o = d.obj then i.k.written o ++ bytes else i.k.written o })) ∧
    (k₁ = k₀ ∨ (errno = EPIPE ∧ SentThr k₀ k₁ i.tid sigPipe) ∨ (errno = EFBIG ∧ SentThr k₀ k₁ i.tid 25)) ∧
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

theorem sentErr_sig {k₀ k₁ k' : LinuxK} {t n m : Nat}
    (h₁ : k₁ = k₀ ∨ (n = EPIPE ∧ SentThr k₀ k₁ t sigPipe) ∨ (n = EFBIG ∧ SentThr k₀ k₁ t 25))
    (h₂ : ∃ k₂, SentThr k₁ k₂ t m ∧ SentProc k₂ k' m) : ∃ σ, k' = withSig k₀ σ := by
  rcases h₁ with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact sent_sig (n := 0) (Or.inl h) h₂
  · exact sent_sig h h₂
  · exact sent_sig h h₂

/-- A failed write changes nothing but the output and the signals. -/
theorem WriteErrPost.kept {i : CallInput LinuxK Nat} {part : List (BitVec 8) → Prop} {n : Nat} {k' : LinuxK}
    (h : WriteErrPost i part n k') : ∃ w σ, k' = withSig { i.k with written := w } σ := by
  obtain ⟨k₀, k₁, h₀, h₁, h₂⟩ := h
  obtain ⟨σ, hk⟩ := sentErr_sig h₁ h₂
  rcases h₀ with h | ⟨-, -, d, bytes, -, -, -, -, h⟩
  · exact ⟨i.k.written, σ, by rw [hk, h]⟩
  · exact ⟨_, σ, by rw [hk, h]⟩

/-- The errors of `write` and `writev`: every number, because of sockets and FUSE. -/
def writeErrnos : List Nat := anyErrno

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
    | .err errno => errno ∈ writeErrnos ∧ WriteErrPost i (fun bytes => bytes.length ≤ count ∧
        ∀ j (h : j < bytes.length), space.content i.k i.user (buf + BitVec.ofNat 64 j) = some bytes[j]) errno e.k') ∨
  (∃ key, r = .block key) ∨ (∃ kind u', r = .restart kind [] u')

end OSWitness.Linux
end
