/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NoResidualEvidence
public import OSWitness.Standard.NoResidualWitness

public section
namespace OSWitness.Standard.NoResidualSample
open OSWitness.Deploy OSWitness.Deploy.NoResidual
open OSWitness.Deploy.Mapping (Upload KernelSample sampled)
open IsaWitness.ModelIface.Step.Export.UserMappedPage (start)
set_option autoImplicit false

/-- Identical boundaries and successful samples leave the selected
intermediate instruction fetch to be checked independently. -/
theorem sampledResidual {pin : Upload} {pre finish : Option KernelSample}
    (ok : sampled pin pre finish = true) :
    ∃ (h h' : RunHistory) (input : Inputs), h.run = h'.run ∧
      Evidence pin pre finish h input ∧ ¬ Evidence pin pre finish h' input :=
  ⟨sample start start, sample device start, attempts, transient.1,
    ⟨ok, transient.2.1⟩, fun bad => transient.2.2 bad.2⟩

end OSWitness.Standard.NoResidualSample
end
