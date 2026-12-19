/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.SealResidencyMigration

public section
namespace OSWitness.Standard.SealResidency
open OSWitness.Deploy OSWitness.Deploy.SealResidency
set_option autoImplicit false

/-- Both endpoints satisfy the page obligation. The same frame reports as
in the good migration cannot rescue the missing leaf at the middle access. -/
theorem transient :
    AtState (records (some 33) true true) 0 .start home ∧
    AtState (records (some 33) true true) 0 (.boundary 0) home ∧
    ¬ Holds (history absent) (records (some 33) true true) := by
  refine ⟨(migration true).start rfl, (migration true).boundary rfl, ?_⟩
  exact missing (tid := 0) (pos := .intermediate 0 0) (s := absent) (va := 37) (a := read)
    rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, .inl rfl, rfl⟩ absentWalk.1

/-- Keep the launch demand and remove the middle attempts. Both absence
of a frame and an off-RAM frame still invalidate the raw observations. -/
theorem idleLoss : Holds (history moved) (records (some 33) true false) ∧
    (∀ va a, ¬ (records (some 33) false false).access 0 (.intermediate 0 0) va a) ∧
    ¬ Holds (history moved) (records none true false) ∧
    ¬ Holds (history moved) (records (some 33) false false) := by
  refine ⟨migration false, ?_, ?_, ?_⟩
  · simp [records]
  · exact notInRam (tid := 0) (pos := .intermediate 0 0) (s := moved) (vpn := 0)
      rfl ⟨rfl, rfl⟩ (by simp [records])
  · exact notInRam (tid := 0) (pos := .intermediate 0 0) (s := moved) (vpn := 0)
      rfl ⟨rfl, rfl⟩ (by simp [records])

/-- Keeping the original frame number after migration reports a resident
but incorrect physical page. -/
theorem wrongFrame : ¬ Holds (history moved) (records (some 32) true true) := by
  intro ok
  obtain ⟨p, hp, _, hw⟩ := ok.accessFrame (tid := 0) (pos := .intermediate 0 0)
    (s := moved) (va := 37) (a := fetch) rfl ⟨rfl, rfl⟩
    ⟨rfl, rfl, rfl, .inr (.inr rfl), rfl⟩
  change some 32 = some p at hp
  cases hp
  rw [movedWalk.2.2] at hw
  contradiction

/-- Retain every legitimate attempt and add one after the final boundary. -/
theorem extraAccess :
    let u := records (some 33) true true
    let extra := fun t pos va a =>
      u.access t pos va a ∨ (t = 0 ∧ pos = .boundary 1 ∧ va = 37 ∧ a = write)
    ¬ Holds (history moved) { u with access := extra } := by
  dsimp only
  exact dangling (tid := 0) (pos := .boundary 1) (va := 37) (a := write)
    (.inr ⟨rfl, rfl, rfl, rfl⟩) rfl

theorem sealResidencyFal : ∃ h input, ¬ Holds h input :=
  ⟨history absent, records (some 33) true true, transient.2.2⟩

end OSWitness.Standard.SealResidency
end
