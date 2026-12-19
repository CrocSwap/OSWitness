/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.VdsoRunInputs
public import OSWitness.Deploy.Mapping

@[expose] public noncomputable section
namespace OSWitness.Deploy.VdsoRun
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Require complete mapped text at every occurrence. Check both live
translations whenever present, without assuming a fixed physical page.
Translation failures do not prove a byte or imply residency. -/
def TextAt (i : Inputs) (t : Nat) (p : RunPoint) (s : State) : Prop :=
  ∀ off b, i.image[off]? = some b →
    let va := i.base + BitVec.ofNat 64 off
    let o := Mapping.observe s va
    i.mapped t p va = some b ∧
    (∀ pa, o.readPA = some pa → o.backing pa = some b) ∧
    (∀ pa, o.fetchPA = some pa → o.backing pa = some b)

/-- Each ordinary entry must have a fetchable instance, including the
last byte of the first instruction. This does not require an actual call. -/
def Available (h : RunHistory) (entry : VA) : Prop :=
  ∃ t p s, h.atPoint t p = some s ∧
    ∀ j : Fin 4, (Mapping.observe s (entry + BitVec.ofNat 64 j.val)).fetchPA.isSome = true

def AtPoint (i : Inputs) (t : Nat) (p : RunPoint) (s : State) : Prop :=
  TextAt i t p s ∧
  ∀ entry, i.allowed entry →
    (∃ x, i.possible t p entry x ∧ x.steps ≠ []) ∧
    ∀ x, i.possible t p entry x → Safe i entry x

/-- Conditional on the caller supplying the complete image, callable set,
all possible prefixes and return markers, and their actual attribution to
the history. A sampled checker process cannot discharge those obligations.
The program reach and syscall fallback checks stay independent. -/
def Holds (h : RunHistory) (input : Inputs) : Prop :=
  input.base.toNat + input.image.length ≤ 2 ^ 64 ∧ InImage input input.trampoline ∧
  (∃ entry, input.allowed entry) ∧
  (∀ entry, input.allowed entry →
    InImage input entry ∧ entry ≠ input.trampoline ∧ Available h entry) ∧
  h.Throughout (AtPoint input)

end OSWitness.Deploy.VdsoRun
end
