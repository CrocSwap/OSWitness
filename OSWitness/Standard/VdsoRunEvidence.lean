/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MappingHost
public import OSWitness.Deploy.VdsoRun
public import OSWitness.Standard.VdsoRunLinux

@[expose] public section
namespace OSWitness.Standard.VdsoRun
open OSWitness.Deploy OSWitness.Deploy.VdsoRun
open OSWitness.Deploy.Mapping (Upload KernelSample sampled)
set_option autoImplicit false

/-- The caller attributes both endpoint pairs to the checker and supplies
the deployed mapping, allowed entries and complete effect histories. The
checker alone cannot identify the deployed process's bytes or calls. -/
def Evidence (pin : Upload) (pre finish : Option KernelSample)
    (first last : Option ImageSample) (h : RunHistory) (input : Inputs) : Prop :=
  sampled pin pre finish = true ∧ linuxSamples first last = true ∧
    Reviewed input ∧ Holds h input

end OSWitness.Standard.VdsoRun
end
