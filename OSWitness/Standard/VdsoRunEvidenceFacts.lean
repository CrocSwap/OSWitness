/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.VdsoRunEvidence
public import OSWitness.Standard.VdsoRunHostFacts

public section
namespace OSWitness.Standard.VdsoRun
open OSWitness.Deploy OSWitness.Deploy.VdsoRun
open OSWitness.Deploy.Mapping (Upload KernelSample sampled)
set_option autoImplicit false

/-- Fix a passing kernel and boot comparison. Even the correct image pin
and two passing image checks permit a mismatched mapped byte. -/
theorem sampledMismatch {pin : Upload} {pre finish : Option KernelSample}
    (ok : sampled pin pre finish = true) :
    ∃ first last input, sampled pin pre finish = true ∧
      linuxSamples first last = true ∧ Reviewed input ∧
      ¬ Evidence pin pre finish first last history input := by
  obtain ⟨a,b,i,images,reviewed,bad⟩ := endpointsInsufficient
  exact ⟨a,b,i,ok,images,reviewed,fun ev => bad ev.2.2.2⟩

end OSWitness.Standard.VdsoRun
end
