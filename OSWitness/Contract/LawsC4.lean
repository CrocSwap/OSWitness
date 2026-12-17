/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Laws
/-!
# C4 laws (Doug D2167): thread wait order, kernel-provided code, silent-event confinement.

Definitions only. A new bundle beside `OSContract.Laws` (which is unchanged): `OSContract.LawsC4`.
These are the OS-side obligations that IsaWitness's multi-threaded run theorems (Lane CO, C1-C3:
`MemModelRunMT`, `local_drf_run`, `vdso_seqlock_snapshot`) name as hypotheses. The bundle is stated
over any `OSContract`; the Linux instance is `Linux/LawsC4Facts`.

* (1) Threads (C4). `ThreadWait`: the key each thread waits on. `ParkWaits`: parking records it.
  `WaitingNotResumed`: no event returns to a thread that still waits, so a parked thread runs again
  only after the step that dequeues it. For a futex word, that step is a `FUTEX_WAKE` on that word
  (`Linux/Calls/Futex`: `WAKE` only dequeues waiters on `uaddr`), a signal, or a timeout. This is
  the happens-before edge `WAKE -> woken thread` that a futex mutex needs for DRF.
  NOTE: today `SwitchFrom` may pick any thread with saved registers, waiting or not, so
  `WaitingNotResumed` is FALSE for `linuxOS`. Piece P4 adds the runnable guard (re-freeze).
* (2) VdsoCode (C5, TODO at `Family/Provided`). `VdsoMapped`: at every resume, the bytes at
  `vdsoBase k` are `vdsoImage`. They are executable, in a `.vdso`-backed region that is not
  user-writable. A consumer that decodes the pinned image (the seqlock reader loop) may therefore
  read the code at its PC from `vdsoImage`.
* (3) Faults, N1 (re-freeze). `SilentConfined`: a silent event (interrupt, preemption,
  migration) changes user-visible content only in the interrupted thread's rseq kernel fields, or
  zeroes lazy-free bytes. `RseqNotSync`: no rseq kernel field is a synchronization location.
  A fault or silent path therefore never writes a byte that a peer may synchronize on. Every
  kernel store a peer can observe is a declared call write or a named environment step
  (`Deploy.EnvAtomicStep`, `OneWord`).
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract)

/-! ## (1) Threads -/

/-- The key each thread waits on (a futex word, a descriptor), or `none` if it is runnable. -/
structure ThreadWait where
  waiting : O.K → O.Tid → Option (BitVec 64)

variable {O}

/-- Parking thread `tid` on `w` records `w` as its wait key. Every other thread's key is kept. -/
def ThreadWait.ParkWaits (W : ThreadWait O) : Prop :=
  ∀ k tid w, W.waiting (O.threads.park k tid w) tid = some w ∧
    ∀ tid', tid' ≠ tid → W.waiting (O.threads.park k tid w) tid' = W.waiting k tid'

/-- No event returns to a thread that waits in the kernel state it returns with. A woken thread was
dequeued first, by the step that ends its wait. -/
def ThreadWait.WaitingNotResumed (W : ThreadWait O) : Prop :=
  ∀ s t k tid r tid' k', O.Event s t k tid (.resume r tid' k') → W.waiting k' tid' = none

variable (O)

/-! ## (2) VdsoCode -/

/-- At every resume, the pinned vDSO image is mapped at `vdsoBase k`: each byte is executable, in a
`.vdso`-backed region that is not user-writable, and its content is the image byte. -/
def OSContract.VdsoMapped : Prop :=
  ∀ s k tid, O.resumeInv s k tid → ∀ (i : Nat) (h : i < O.provided.vdsoImage.length),
    let va := O.provided.vdsoBase k + BitVec.ofNat 64 i
    O.space.execAllowed k va ∧
    (∃ r, O.space.region k va = some r ∧ r.backing = .vdso ∧ r.perms.write = false) ∧
    O.space.content k (userSide s) va = some (O.provided.vdsoImage[i]'h)

/-! ## (3) Faults: N1 confinement of silent events -/

/-- A silent event of `tid` changes user-visible content only in `tid`'s rseq kernel fields, or by
zeroing a lazy-free byte. -/
def OSContract.SilentConfined : Prop :=
  ∀ u k tid u' k', O.faults.silent u k tid u' k' → ∀ va,
    O.space.content k' u' va ≠ O.space.content k u va →
      (∃ r, O.threads.rseq k tid = some r ∧ InBuffers r.kernelFields va) ∨
      (O.space.lazyFree k va ∧ O.space.content k' u' va = some 0#8)

/-- In every state satisfying the invariant, no rseq kernel field is a synchronization location. -/
def OSContract.RseqNotSync : Prop :=
  ∀ k, O.inv k → ∀ tid r va, O.threads.rseq k tid = some r → InBuffers r.kernelFields va →
    ¬ O.threads.syncLocs k va

/-! ## The bundle -/

/-- The C4 laws of an instance with wait keys `W`. -/
structure OSContract.LawsC4 (W : ThreadWait O) : Prop where
  parkWaits : W.ParkWaits
  waitingNotResumed : W.WaitingNotResumed
  vdsoMapped : O.VdsoMapped
  silentConfined : O.SilentConfined
  rseqNotSync : O.RseqNotSync

end OSWitness.Contract
end
