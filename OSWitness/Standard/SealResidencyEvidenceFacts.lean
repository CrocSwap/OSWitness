/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.SealResidencyEvidence
public import OSWitness.Standard.SealResidencyReject

public section
namespace OSWitness.Standard.SealResidency
open OSWitness.Deploy OSWitness.Deploy.SealResidency
open OSWitness.Deploy.Mapping (Upload KernelSample sampled)
set_option autoImplicit false

/-- Even with identical run boundaries and accepted samples, the middle
walk can distinguish a valid migration from a missing live leaf. -/
theorem sampledGap {pin : Upload} {pre finish : Option KernelSample}
    (ok : sampled pin pre finish = true) :
    ∃ h h' : RunHistory, ∃ input : Inputs, h.run = h'.run ∧ Evidence pin pre finish h input ∧
      ¬ Evidence pin pre finish h' input := by
  exact ⟨history moved, history absent, records (some 33) true true,
    rfl, ⟨ok, migration true⟩, fun bad => transient.2.2 bad.2⟩

end OSWitness.Standard.SealResidency
end
