/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.EffectsDefs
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
  /-- Kernel fields the kernel only clears (Linux `rseq_cs`: one 8-byte `put_user(0, …)`): each is
  either kept or all zero after an update (Doug 17:57Z, spine package item 2). -/
  zeroFields : List Buffer

/-- The update of one preemption, migration or signal delivery: only the kernel fields change, each
zero-only field is kept or cleared, and every register is kept except that PC may move to the abort
address when it was inside the named critical section. The OS may fail the fixup before PC moves
(Linux 7.0 `rseq_update_usr` stores the ids, then `rseq_cs := 0`, then sets the PC; a failing store
returns first and forces `SIGSEGV`), so inside the section the registers are redirected or kept (Doug
D2276, burn-5 C2). So no consumer may rely on the abort redirect after a silent step (v1 consumers
use `critical = none`). Keeping the registers only together with a pending forced `SIGSEGV` needs
signal state in the law: OPEN row in docs/C4-OBLIGATION-MAP.md. -/
def RseqUpdate (reg : Option RseqReg) (u u' : UserSide) : Prop :=
  match reg with
  | none => u' = u
  | some r =>
    MemConfinedT r.kernelFields u.mem u'.mem ∧ u'.map = u.map ∧
    (∀ b ∈ r.zeroFields, (∀ i < b.len, u'.mem (b.base + BitVec.ofNat 64 i) = u.mem (b.base + BitVec.ofNat 64 i)) ∨
      ∀ i < b.len, u'.mem (b.base + BitVec.ofNat 64 i) = some 0#8) ∧
    match r.critical u.mem with
    | some (start, len, abort) =>
        if start ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < start + len then
          u'.regs = { u.regs with pc := BitVec.ofNat 64 abort } ∨ u'.regs = u.regs
        else u'.regs = u.regs
    | none => u'.regs = u.regs

end OSWitness.Contract
end
