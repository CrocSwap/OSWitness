/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.SealResidencyFacts
public import OSWitness.Standard.SealResidencyWalks

public section
namespace OSWitness.Standard.SealResidency
open OSWitness.Deploy OSWitness.Deploy.SealResidency
open IsaWitness.Std (State)
set_option autoImplicit false

private theorem indexed (middle : State) (frame : Option Nat) (ram demand : Bool) :
    Indexed (history middle) (records frame ram demand) := by
  intro tid pos hr
  have inScope : tid = 0 ∧ recorded pos = true := by
    rcases hr with ⟨vpn, h, _⟩ | ⟨_, _, h, hi, _⟩
    · simp [records] at h
      exact h.1
    · exact ⟨h, hi⟩
  obtain ⟨rfl, hi⟩ := inScope
  cases pos with
  | start => exact ⟨home, rfl⟩
  | boundary i =>
    cases i with
    | zero => exact ⟨home, rfl⟩
    | succ i => cases hi
  | intermediate n i =>
    cases n <;> cases i
    · exact ⟨middle, rfl⟩
    all_goals cases hi

private theorem point (pos : RunPoint) (s : State) (p : Nat) (demand : Bool)
    (frame : (records (some 33) true demand).frame 0 pos 0 = some p)
    (ram : (records (some 33) true demand).inRam 0 pos p = true)
    (walk : backing s 37 read = some (p * 4096 + 37) ∧
      backing s 37 write = some (p * 4096 + 37) ∧ backing s 37 fetch = some (p * 4096 + 37)) :
    AtState (records (some 33) true demand) 0 pos s := by
  intro vpn sel
  have hz : vpn = 0 := by
    have h := sel.1
    simp [records] at h
    exact h.2
  subst vpn
  refine ⟨p, frame, ram, ?_⟩
  rintro va a _ ⟨_, _, rfl, h, _⟩
  rcases h with rfl | rfl | rfl
  · exact walk.1
  · exact walk.2.1
  · exact walk.2.2

/-- Frame 32 at launch, 33 during migration, then 32 again. The intervening
page remains in RAM whether or not a user attempt occurs there. -/
theorem migration (demand : Bool) :
    Holds (history moved) (records (some 33) true demand) := by
  refine ⟨⟨0, .start, home, 37, read, rfl, ⟨rfl, rfl⟩,
    ⟨rfl, rfl, rfl, .inl rfl, trivial⟩, rfl⟩, indexed _ _ _ _, ?_, ?_⟩
  · intro t n hn
    exact ite_eq_right fun he => Nat.not_lt_zero _ (he.2 ▸ hn)
  · intro t pos s hs
    cases pos with
    | start =>
      simp [RunHistory.atPoint, history] at hs
      obtain ⟨rfl, he⟩ := hs
      subst s
      exact point .start home 32 demand rfl rfl homeWalk
    | boundary i =>
      have hm := List.mem_of_getElem? hs
      simp [history] at hm
      obtain ⟨rfl, he⟩ := hm
      subst s
      exact point (.boundary i) home 32 demand rfl rfl homeWalk
    | intermediate n i =>
      have hm : s ∈ (history moved).between t n := List.mem_of_getElem? hs
      simp [history] at hm
      obtain ⟨⟨rfl, _⟩, he⟩ := hm
      subst s
      exact point (.intermediate n i) moved 33 demand rfl rfl movedWalk

theorem sealResidencySat : ∃ h input, Holds h input :=
  ⟨history moved, records (some 33) true true, migration true⟩

end OSWitness.Standard.SealResidency
end
