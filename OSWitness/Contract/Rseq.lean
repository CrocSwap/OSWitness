/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Effects
/-!
# Restartable regions (DESIGN §13 A-F4). Definitions only; OS-generic (E4).

A thread may register a kernel-written region. On preemption, migration or signal delivery, the
kernel may rewrite the region's named fields. If the interrupted PC is inside the critical section
the region names, `[start, start + len)`, PC is redirected to the abort address. The layout (Linux
`struct rseq`) is the OS instance's: `OSWitness.Linux.linuxRseq`.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
set_option autoImplicit false

/-- A registered restartable region: the fields the kernel writes, and the critical section
(start, length, abort address) it names in user memory, if any. -/
structure RseqReg where
  kernelFields : List Buffer
  critical : (VA → Option (BitVec 8)) → Option (Nat × Nat × Nat)

/-- The update of one preemption, migration or signal delivery: only the kernel fields change, and
PC moves to the abort address exactly when it was inside the named critical section. Every other
register is kept. -/
def RseqUpdate (reg : Option RseqReg) (u u' : UserSide) : Prop :=
  match reg with
  | none => u' = u
  | some r =>
    MemConfined r.kernelFields u.mem u'.mem ∧ u'.map = u.map ∧
    match r.critical u.mem with
    | some (start, len, abort) =>
        if start ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < start + len then
          u'.regs = { u.regs with pc := BitVec.ofNat 64 abort }
        else u'.regs = u.regs
    | none => u'.regs = u.regs

end OSWitness.Contract
end
