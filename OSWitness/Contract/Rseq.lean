/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Effects
/-!
# Restartable sequences (DESIGN §13 A-F4). Definitions only.

Once a thread registers its `struct rseq` area, preemption, migration and signal delivery update the
area's `cpu_id_start` (offset 0), `cpu_id` (4), `node_id` (20) and `mm_cid` (24). If the interrupted
PC lies in the critical section that `rseq_cs` (offset 8) names, `[start_ip, start_ip +
post_commit_offset)`, PC is redirected to `abort_ip` and `rseq_cs` is cleared.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
set_option autoImplicit false

/-- A registered rseq area and its signature. -/
structure RseqReg where
  area : VA
  sig : BitVec 32

/-- The `struct rseq` fields the kernel writes on preemption, migration or signal delivery. -/
def rseqKernelFields (r : RseqReg) : List Buffer :=
  [⟨r.area, 4⟩, ⟨r.area + 4#64, 4⟩, ⟨r.area + 8#64, 8⟩, ⟨r.area + 20#64, 4⟩,
   ⟨r.area + 24#64, 4⟩]

/-- Little-endian value of `n` bytes the process reads at `va`, if all are readable. -/
def readLE (m : VA → Option (BitVec 8)) (va : VA) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => do
    let b ← m va
    let rest ← readLE m (va + 1#64) n
    pure (b.toNat + 256 * rest)

/-- The critical section `rseq_cs` names: `start_ip`, `post_commit_offset`, `abort_ip`. -/
def rseqSection (m : VA → Option (BitVec 8)) (r : RseqReg) : Option (Nat × Nat × Nat) := do
  let cs ← readLE m (r.area + 8#64) 8
  if cs = 0 then none else
  let csva := BitVec.ofNat 64 cs
  let start ← readLE m (csva + 8#64) 8
  let len ← readLE m (csva + 16#64) 8
  let abort ← readLE m (csva + 24#64) 8
  pure (start, len, abort)

/-- The rseq update of one preemption, migration or signal delivery: only the kernel fields of the
area change, and PC moves to `abort_ip` exactly when it was inside the named critical section.
Every other register is kept. -/
def RseqUpdate (reg : Option RseqReg) (u u' : UserSide) : Prop :=
  match reg with
  | none => u' = u
  | some r =>
    MemConfined (rseqKernelFields r) u.mem u'.mem ∧ u'.map = u.map ∧
    match rseqSection u.mem r with
    | some (start, len, abort) =>
        if start ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < start + len then
          u'.regs = { u.regs with pc := BitVec.ofNat 64 abort }
        else u'.regs = u.regs
    | none => u'.regs = u.regs

end OSWitness.Contract
end
