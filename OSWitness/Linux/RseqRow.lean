/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Rseq
/-!
# `rseq(rseq, len, flags, sig)` (arm64 nr 293; A-F4)

kernel/rseq.c:547. Unregister (`RSEQ_FLAG_UNREGISTER`, bit 0) needs the registered area, length
and signature (EINVAL, EPERM) and resets the ids (writes the struct, EFAULT on failure). Register
on a thread with an area: EBUSY for the same area, length and signature, else EINVAL/EPERM; a
fresh registration checks length and alignment (EINVAL) and initializes the kernel fields
(`rseq_cs` 0, `cpu_id_start`/`cpu_id` uninitialized, `node_id`, `mm_cid` 0; EFAULT on failure).
The kernel writes only inside the struct, and only the calling thread's registration changes.
Errors leave the registration as it was.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrRseq : Nat := 293

def rseqErrnos : List Nat := [EBUSY, EFAULT, EINVAL, EPERM]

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
    | .err n => n ∈ rseqErrnos ∧ e.k' = i.k ∧
        (n = EBUSY → i.k.rseqReg i.tid = some (area, len, sig))

/-- The registered area of thread `tid` as the contract's named kernel-written region (C5). -/
def linuxRseqOf (k : LinuxK) (tid : Nat) : Option RseqReg :=
  (k.rseqReg tid).map fun a => linuxRseq a.1

end OSWitness.Linux
end
