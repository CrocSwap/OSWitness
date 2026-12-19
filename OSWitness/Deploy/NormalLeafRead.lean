/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.RunHistory
public import IsaWitness.Arch.Export.UserMachine

@[expose] public noncomputable section
namespace OSWitness.Deploy.NormalLeaf
open OSWitness.Machine IsaWitness.Std.Translate
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The supplied selection includes each byte at its original virtual address.
Different top bytes and repeated visits to a state remain distinguishable. -/
abbrev Selection := Nat → RunPoint → VA → Prop

/-- A selected read needs a supported configuration, a reached leaf and a
successful EL0 data translation. This excludes vacuous uses of NormalLeaf. -/
def ReadAt (s : State) (x : VA) : Prop :=
  (el0ReadPA? s x).isSome = true ∧
  ∃ c level addr d t, cfgAt s x = some c ∧
    (translate c (memOf s) ⟨false, true, false, true⟩ x).leaf = some (level, addr, d, t) ∧
    (c.attrs ⟨false, true, false, true⟩ d.toNat).device = false

/-- Nonempty reads with a recorded state for each selected occurrence.
OPEN: selection of all relevant EL0 reads, attribution to the run, and
completeness of the supplied observations between boundaries. -/
def Reads (h : RunHistory) (sel : Selection) : Prop :=
  (∃ tid pos x, sel tid pos x) ∧
  (∀ tid pos x, sel tid pos x → (h.atPoint tid pos).isSome = true) ∧
  h.Throughout fun tid pos s => ∀ x, sel tid pos x → ReadAt s x

end OSWitness.Deploy.NormalLeaf
end
