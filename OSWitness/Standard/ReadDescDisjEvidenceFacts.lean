/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.ReadDescDisjEvidence
public import OSWitness.Standard.ReadDescDisjControls

public section
namespace OSWitness.Standard.ReadDescDisj
open OSWitness.Deploy OSWitness.Deploy.ReadDescDisj
open OSWitness.Deploy.Mapping (Upload KernelSample sampled)
set_option autoImplicit false

/-- A transient descriptor alias changes the verdict even though the
external samples and the recorded run boundaries are unchanged. -/
theorem sampledAlias {pin : Upload} {pre finish : Option KernelSample}
    (ok : sampled pin pre finish = true) :
    ∃ (h h' : RunHistory) (input : Inputs), h.run = h'.run ∧
      Evidence pin pre finish h input ∧ ¬ Evidence pin pre finish h' input := by
  obtain ⟨h,h',input,_,_,_,same,_,_,_,_,_,_,_,_,_,_,_,_,stable,bad⟩ := transient
  exact ⟨h,h',input,same,⟨ok,stable⟩,fun rejected => bad rejected.2⟩

end OSWitness.Standard.ReadDescDisj
end
