/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.RunHistory

@[expose] public noncomputable section
namespace OSWitness.Deploy.VdsoRun
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Raw effect record for one instruction in a possible invocation prefix.
The producer must include all system-register writes, even if they write
back the old value. A return requires an independent post-state sample. -/
structure Step where
  pc : VA
  word : BitVec 32
  sysWrites : List String
  isReturn : Bool
  returned : Option UserRegs

structure Invocation where
  initial : UserRegs
  steps : List Step

/-- The expected bytes and ordinary callable entries come from independent
image review. The signal restorer is a separate kernel interface. The caller
owes the base, restorer, mapped byte view and all possible prefixes for every
allowed entry at each occurrence, including divergent and faulting paths.
Neither execution reach nor syscall fallback follows from these inputs. -/
structure Inputs where
  base : VA
  image : List (BitVec 8)
  trampoline : VA
  allowed : VA → Prop
  mapped : Nat → RunPoint → VA → Option (BitVec 8)
  possible : Nat → RunPoint → VA → Invocation → Prop

/-- AAPCS64 base convention. Only the low 64 bits of V8 through V15
are callee-saved. SP is separate from the general registers. -/
def Restored (a b : UserRegs) : Prop :=
  b.sp = a.sp ∧
  (∀ i : Fin 31, 19 ≤ i.val → i.val ≤ 29 → b.gpr i = a.gpr i) ∧
  (∀ j : Fin 32, 8 ≤ j.val → j.val ≤ 15 →
    (b.vlow j).extractLsb' 0 64 = (a.vlow j).extractLsb' 0 64)

def InImage (i : Inputs) (pc : VA) : Prop :=
  pc.toNat % 4 = 0 ∧ i.base.toNat ≤ pc.toNat ∧
  pc.toNat + 4 ≤ i.base.toNat + i.image.length

/-- All four bytes are part of the independently expected text. -/
def Instruction (i : Inputs) (s : Step) : Prop :=
  InImage i s.pc ∧ s.pc ≠ i.trampoline ∧
  ∀ j : Fin 4, i.image[s.pc.toNat - i.base.toNat + j.val]? =
    some (s.word.extractLsb' (8 * j.val) 8)

def Safe (i : Inputs) (entry : VA) (x : Invocation) : Prop :=
  x.initial.pc = entry ∧
  (∀ first rest, x.steps = first :: rest → first.pc = entry) ∧
  ∀ step ∈ x.steps, Instruction i step ∧ step.sysWrites = [] ∧
    (step.isReturn = true ↔ step.returned.isSome = true) ∧
    (∀ r, step.returned = some r → Restored x.initial r)

end OSWitness.Deploy.VdsoRun
end
