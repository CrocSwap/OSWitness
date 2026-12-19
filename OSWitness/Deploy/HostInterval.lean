/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace OSWitness.Deploy
set_option autoImplicit false

/-- A supplied sequence with two distinct sampling positions. The caller
must account for every relevant intermediate change and page event. -/
structure HostInterval (α : Type) where
  launch : α
  interior : List α
  finish : α

def HostInterval.Throughout {α : Type} (h : HostInterval α) (p : α → Prop) : Prop :=
  p h.launch ∧ (∀ point ∈ h.interior, p point) ∧ p h.finish

end OSWitness.Deploy
end
