/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NormalLeaf
public import OSWitness.Standard.NormalLeafExample

@[expose] public section
namespace OSWitness.Standard.NormalLeaf
open IsaWitness.Chip.GB10 (gb10)
open OSWitness.Deploy.NormalLeaf
set_option autoImplicit false

/-- One varying feature line and identical remaining lines. The raw count
can be varied independently of the list of tokenized feature lines. -/
def sample (row : List String) : CpuSample :=
  ⟨gb10.peCount, row :: List.replicate (gb10.peCount - 1) ["fp", "asimd"]⟩

def control : Inputs :=
  ⟨selection, some (sample ["fp"]), some (sample ["fp"])⟩

end OSWitness.Standard.NormalLeaf
end
