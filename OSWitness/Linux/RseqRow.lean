/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Rseq
public import OSWitness.Linux.Signals
/-!
# `rseq(rseq, len, flags, sig)` (arm64 nr 293; A-F4)

kernel/rseq.c:547. Unregister (`RSEQ_FLAG_UNREGISTER`, bit 0) needs the registered area, length
and signature (EINVAL, EPERM) and resets the ids (writes the struct, EFAULT on failure). Register
on a thread with an area: EBUSY for the same area, length and signature, else EINVAL/EPERM; a
fresh registration checks length and alignment (EINVAL) and initializes the kernel fields
(`rseq_cs` 0, `cpu_id_start`/`cpu_id` uninitialized, `node_id`, `mm_cid` 0; EFAULT on failure).
The kernel writes only inside the struct, and only the calling thread's registration changes.
Errors leave the registration as it was. A failed unregister ID reset forces SIGSEGV on the caller
(rseq.c:389-409 `rseq_reset_ids`; reviewer-3 B5-H5).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrRseq : Nat := 293

def rseqErrnos : List Nat := [EBUSY, EFAULT, EINVAL, EPERM]

/-- `K` after `force_sig(SIGSEGV)` on thread `tid` (kernel/signal.c force_sig_info_to_task): the
thread's pending set gains SIGSEGV; if SIGSEGV was blocked or ignored, its disposition becomes
SIG_DFL and the thread unblocks it. SIGSEGV is a coredump signal, so there is no group fan-out. -/
def rseqForcedSegv (k k' : LinuxK) (tid : Nat) : Prop :=
  ∃ ss, k' = withSig k ss ∧ ss.sharedPending = k.sig.sharedPending ∧ ss.altStack = k.sig.altStack ∧
    ss.pending = (fun t => if t = tid then k.sig.pending t ||| sigBit 11 else k.sig.pending t) ∧
    (∀ t, t ≠ tid → ss.blocked t = k.sig.blocked t) ∧
    (ss.blocked tid = k.sig.blocked tid ∨ ss.blocked tid = k.sig.blocked tid &&& ~~~sigBit 11) ∧
    (∀ s, s ≠ 11 → ss.action s = k.sig.action s)

def rseqRow : CallRow LinuxK Nat := fun i r =>
  let area := i.args 0
  let len := (i.args 1).toNat % 2 ^ 32
  let unreg := (i.args 2).getLsbD 0
  let sig := (i.args 3).setWidth 32
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.mapEdits = [] ∧
    (∀ b ∈ e.writes, b = ⟨area, len⟩) ∧
    match e.ret with
    | .ok v => v = 0#64 ∧ ∃ reg, e.k' = { i.k with rseqReg := reg } ∧
        (∀ t, t ≠ i.tid → reg t = i.k.rseqReg t) ∧
        (unreg = true → i.k.rseqReg i.tid = some (area, len, sig) ∧ reg i.tid = none) ∧
        (unreg = false → i.k.rseqReg i.tid = none ∧ reg i.tid = some (area, len, sig))
    | .err n => n ∈ rseqErrnos ∧
        (n = EFAULT ∧ unreg = true → rseqForcedSegv i.k e.k' i.tid) ∧
        (¬ (n = EFAULT ∧ unreg = true) → e.k' = i.k) ∧
        (n = EBUSY → i.k.rseqReg i.tid = some (area, len, sig))

/-- The registered area of thread `tid` as the contract's named kernel-written region (C5). -/
def linuxRseqOf (k : LinuxK) (tid : Nat) : Option RseqReg :=
  (k.rseqReg tid).map fun a => linuxRseq a.1

end OSWitness.Linux
end
