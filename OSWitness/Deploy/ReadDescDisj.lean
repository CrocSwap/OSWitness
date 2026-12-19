/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.RunHistory
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
namespace OSWitness.Deploy.ReadDescDisj
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- Raw VA domains at a thread occurrence. Readability need not be exercised
by an instruction. Walk addresses are independent of the readable addresses. -/
structure Inputs where
  readable : Nat → RunPoint → BitVec 64 → Prop
  walk : Nat → RunPoint → BitVec 64 → Prop

/-- OPEN for the caller. Include all readable aliases and every configured
walk VA, even where translation faults. Separately, the caller owes the
history's fidelity and coverage through remaps and resumes. -/
def Complete (h : RunHistory) (input : Inputs) : Prop :=
  ∀ t p s, h.atPoint t p = some s →
    (∀ x pa, el0ReadPA? s x = some pa → input.readable t p x) ∧
    (∀ y c, cfgAt s y = some c → input.walk t p y)

/-- The walk's read list records descriptor bases even on a fault. Compare
all eight physical bytes, for fetch and data accesses of any alignment. -/
def AtState (s : State) (readable walk : BitVec 64 → Prop) : Prop :=
  ∀ y, walk y → ∃ c, cfgAt s y = some c ∧
    ∀ x, readable x → ∀ pa, el0ReadPA? s x = some pa →
      ∀ acc : Access, ∀ a ∈ (translate c (memOf s) acc y).reads, ∀ i < 8, pa ≠ a + i

/-- Library relation on the supplied domains. Neither endpoint samples
nor a proof for a partial selection discharge D-READDESCDISJ. -/
def Holds (h : RunHistory) (input : Inputs) : Prop :=
  h.Throughout fun t p s => AtState s (input.readable t p) (input.walk t p)

end OSWitness.Deploy.ReadDescDisj
end
