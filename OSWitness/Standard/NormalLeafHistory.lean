/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.NormalLeafControls

public section
namespace OSWitness.Standard.NormalLeaf
open OSWitness.Deploy OSWitness.Deploy.NormalLeaf
open IsaWitness.Std (State)
open IsaWitness.ModelIface.Step.Export.UserMappedPage
set_option autoImplicit false

/-- Both endpoints stay fixed. The selected tagged access during the remap
decides the obligation for this history. -/
theorem reads_iff (s : State) : Reads (history s) selection ↔ ReadAt s tag := by
  constructor
  · intro ok
    exact ok.2.2.2 0 (.intermediate 0 0) s rfl tag ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩
  intro good
  refine ⟨⟨0, .start, 0, rfl, .inl ⟨rfl, rfl⟩⟩, ?_, ?_, ?_⟩
  · rintro _ _ _ ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> rfl
  · intro t n hn
    exact ite_eq_right fun eq => Nat.not_lt_zero _ (eq.2 ▸ hn)
  · rintro _ _ a hs _ ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · cases (show some start = some a from hs)
      exact endpoints.2
    · cases (show some s = some a from hs)
      exact good
    · cases (show some start = some a from hs)
      exact endpoints.2

theorem normalHistory : Reads (history (edit 0x43)) selection :=
  (reads_iff _).mpr remapped.2

theorem deviceHistory : ¬ Reads (history (edit 0x4f)) selection :=
  fun ok => deviceRead.2 ((reads_iff _).mp ok)

end OSWitness.Standard.NormalLeaf
end
