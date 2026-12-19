/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NormalLeaf
public import OSWitness.Standard.NormalLeafExample

@[expose] public section
namespace OSWitness.Standard.NormalLeaf
open OSWitness.Deploy.NormalLeaf
set_option autoImplicit false

/-- One varying feature line and nineteen identical lines. The raw count
can be varied independently of the list of tokenized feature lines. -/
def sample (row : List String) : CpuSample :=
  ⟨20, row :: List.replicate 19 ["fp", "asimd"]⟩

def control : Inputs :=
  ⟨selection, some (sample ["fp"]), some (sample ["fp"])⟩

end OSWitness.Standard.NormalLeaf
end
