/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Chip.El0Profile
public import OSWitness.Chip.Interface
public import IsaWitness.Chip.Interface.Discharge

@[expose] public noncomputable section
namespace OSWitness.Standard.V1Cfg
open IsaWitness.Chip (MatchesChipFull)
open IsaWitness.Chip.GB10 (gb10)
set_option autoImplicit false

/-- The kernel-visible register triple is checked on every CPU during generation.
The feature parameter still covers decisions the chip profile leaves open. -/
def gb10IdView (F₀ : ArmFull.Feature → Bool) : OSWitness.Chip.IdView :=
  ⟨OSWitness.Generated.ctr, OSWitness.Generated.dczid, OSWitness.Generated.cntfrq, F₀⟩

/-- A matching chip profile alone does not imply agreement on the user-visible registers.
Require the same view on every core in the placement. -/
def gb10Chip (F₀ : ArmFull.Feature → Bool) : OSWitness.Chip.ChipAssumptions :=
  ⟨fun _ s => MatchesChipFull gb10 s.regs ∧ OSWitness.Chip.idViewOf s = gb10IdView F₀⟩

end OSWitness.Standard.V1Cfg
end
