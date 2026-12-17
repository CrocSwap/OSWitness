/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1Witness
/-!
# The card's chip-feature premise holds at the v1 witness state (Doug D2060 witness audit)

phasec `TrustV.feat` asks `featureAt s.regs .FEAT_DIT = true ∧ featureAt s.regs .FEAT_SSBS = true`.
It holds at `V1Witness`'s concrete state `V1W11M.stM` (W11's state), which satisfies
`MatchesChipFull gb10`
(`st_matched`): both features are implemented on every GB10 core (`GB10Data`), so `gb10Feat`
gives them at any matching state. This is a non-vacuity witness, not a new premise.
-/
@[expose] public section
namespace OSWitness.Standard.V1FeatWitness
open OSWitness.Standard.V1Cfg OSWitness.Standard.V1Witness
open IsaWitness.Chip.GB10 (core)
open OSWitness.Standard.V1W11M renaming stM → st
set_option autoImplicit false

/-- FEAT_DIT and FEAT_SSBS are implemented on every GB10 core (decided over all 20). -/
theorem gb10_dit_ssbs_all : ∀ i : Fin 20,
    (core i).implemented .FEAT_DIT = some true ∧ (core i).implemented .FEAT_SSBS = some true := by
  decide

/-- **`TrustV.feat` witness**: at the v1 witness state, FEAT_DIT and FEAT_SSBS are on. -/
theorem st_feat : IsaWitness.Std.featureAt st.regs .FEAT_DIT = true ∧
    IsaWitness.Std.featureAt st.regs .FEAT_SSBS = true :=
  ⟨gb10Feat st_matched .FEAT_DIT true (fun i => (gb10_dit_ssbs_all i).1),
   gb10Feat st_matched .FEAT_SSBS true (fun i => (gb10_dit_ssbs_all i).2)⟩

end OSWitness.Standard.V1FeatWitness
