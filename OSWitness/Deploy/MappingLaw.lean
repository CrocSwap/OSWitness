/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Mapping
public import OSWitness.Deploy.RunHistory

@[expose] public noncomputable section
namespace OSWitness.Deploy.Mapping
open OSWitness.Machine
set_option autoImplicit false

/-- The caller supplies the complete virtual footprint and a separate
expected view at each occurrence. A legitimate write can change the view. -/
structure Contract where
  foot : VA → Prop
  view : Nat → RunPoint → VA → Option Expected

/-- Require at least one accessible launch byte. Cover every recorded point
without filtering by successful observations, stable frames or thread IDs.
Actual execution and adequacy of the supplied history remain premises. -/
def Holds (c : Contract) (h : RunHistory) : Prop :=
  (∃ tid s va, h.run.start tid = some s ∧ c.foot va ∧ (observe s va).Accessible) ∧
  h.Throughout fun tid pos s => AtState c.foot (c.view tid pos) s

end OSWitness.Deploy.Mapping
end
