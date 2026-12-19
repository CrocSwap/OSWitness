/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NormalLeafEvidence
public import OSWitness.Standard.NormalLeafWitness

public section
namespace OSWitness.Standard.NormalLeaf
open OSWitness.Deploy OSWitness.Deploy.NormalLeaf
open OSWitness.Deploy.Mapping (Upload KernelSample sampled)
set_option autoImplicit false

/-- Fix the CPU feature observations and upload samples. A transient
Device leaf still falsifies the mapping condition. -/
theorem sampledDevice {pin : Upload} {pre finish : Option KernelSample}
    (ok : sampled pin pre finish = true) :
    ∃ (h h' : RunHistory) (input : Inputs), h.run = h'.run ∧
      Evidence pin pre finish h input ∧ ¬ Evidence pin pre finish h' input :=
  ⟨history (edit 0x43), history (edit 0x4f), control, rfl,
    ⟨ok, accepts⟩, fun bad => rejectsDevice bad.2⟩

end OSWitness.Standard.NormalLeaf
end
