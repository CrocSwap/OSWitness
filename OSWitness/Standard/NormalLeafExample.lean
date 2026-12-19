/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NormalLeafReadFacts
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

@[expose] public noncomputable section
namespace OSWitness.Standard.NormalLeaf
set_option autoImplicit false
open OSWitness.Deploy OSWitness.Deploy.NormalLeaf OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Export.UserMappedPage

/-- Jointly observe successful translation and the selected MAIR attribute. -/
def probe (s : State) (m : Nat → BitVec 8) (x : VA) : Option (Nat × Bool) := do
  let c ← cfgAt s x
  let walk := translate c m ⟨false,true,false,true⟩ x
  let (pa, _) ← okResult walk
  let (_, _, d, _) ← walk.leaf
  pure (pa, (c.attrs ⟨false,true,false,true⟩ d.toNat).device)

/-- Change the backing frame and the low descriptor byte at VA zero. -/
def edit (b : BitVec 8) : State :=
  { start with mem := ((start.mem.insert 12288 b).insert 12289 0x17).insert 135168 0 }

def newMem (b : BitVec 8) (a : Nat) : BitVec 8 :=
  if 135168 = a then 0 else if 12289 = a then 0x17 else if 12288 = a then b else (lookup a).getD 0

def tag : VA := 0xab00000000000000

/-- Two observations of VA zero with a tagged read during a temporary remap. -/
def history (middle : State) : RunHistory where
  run := {
    init := start.mem
    start := fun t => if t = 0 then some start else none
    states := fun t => if t = 0 then [start] else []
    output := ([], []) }
  between t n := if t = 0 ∧ n = 0 then [middle] else []

def selection : Selection := fun t p x =>
  t = 0 ∧ ((p = .start ∧ x = 0) ∨ (p = .intermediate 0 0 ∧ x = tag) ∨
    (p = .boundary 0 ∧ x = 0))

end OSWitness.Standard.NormalLeaf
end
