/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MappingHost
public import OSWitness.Deploy.SealResidency

@[expose] public section
namespace OSWitness.Deploy.SealResidency
open OSWitness.Deploy.Mapping (Upload KernelSample sampled)
set_option autoImplicit false

/-- The upload and boot observations identify the sampled host. The
deployment separately supplies the history, live locks and RAM inventory. -/
def Evidence (pin : Upload) (pre finish : Option KernelSample)
    (h : RunHistory) (input : Inputs) : Prop :=
  sampled pin pre finish = true ∧ Holds h input

end OSWitness.Deploy.SealResidency
end
