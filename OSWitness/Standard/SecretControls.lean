/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.SecretLifetimeFacts

public section
namespace OSWitness.Standard
open OSWitness.Linux (pageSize)
set_option autoImplicit false

private def moving : SecretLifetime where
  firstInput := 2
  finish := 4
  lockCompleted t p := t = 1 ∧ p = 0
  locked t p := 1 ≤ t ∧ p = 0
  backing t p := if p = 0 then some (if t < 3 then 4 else 5) else none
  occupied t p := t = 2 ∧ p = 0
  persisted _ frame := frame = 7
  coreDump _ := False

private theorem hit : DeclaredPage [⟨1, pageSize⟩] 0 :=
  ⟨_, .head _, by decide, by decide⟩

private theorem protectedMoving : moving.Safe [⟨1, pageSize⟩] := by
  refine ⟨List.cons_ne_nil _ _, ?_, by decide, fun _ _ h => h, ?_⟩
  · intro r mem
    rw [List.mem_singleton.mp mem]
    unfold DeclaredRange.Valid
    decide
  · rintro page ⟨r, mem, _, upper⟩
    rw [List.mem_singleton.mp mem] at upper
    have eq : page = 0 := Nat.eq_zero_of_le_zero upper
    subst page
    refine ⟨⟨1, by decide, ⟨rfl, rfl⟩, fun u hu _ => ⟨⟨hu, rfl⟩, _, rfl⟩⟩, ?_⟩
    intro t _ used
    obtain ⟨rfl, _⟩ := used
    refine ⟨Nat.le_refl _, ?_⟩
    intro u _ _ frame backing
    have same : (if u < 3 then 4 else 5) = frame := Option.some.inj backing
    change frame ≠ 7
    rw [← same]
    split <;> decide

/-- The page is occupied at event 2, moves to another frame and is
protected through event 4. An unrelated frame may be persisted. -/
theorem secretLifetimeSat : ∃ h : SecretLifetime,
    h.Safe [⟨1, pageSize⟩] ∧ h.occupied 2 0 ∧ ¬ h.occupied 4 0 ∧
    h.backing 2 0 = some 4 ∧ h.backing 4 0 = some 5 ∧ h.persisted 4 7 :=
  ⟨moving, protectedMoving, ⟨rfl, rfl⟩, fun h => (by decide : 4 ≠ 2) h.1, rfl, rfl, rfl⟩

/-- A write to the new frame after the page stops holding data is enough
to invalidate protection. -/
theorem secretLifetimeFal : ∃ h : SecretLifetime,
    h.occupied 2 0 ∧ ¬ h.occupied 4 0 ∧ h.backing 4 0 = some 5 ∧ h.persisted 4 5 ∧
    ¬ h.Safe [⟨1, pageSize⟩] := by
  let h := { moving with persisted := fun t f => t = 4 ∧ f = 5 }
  refine ⟨h, ⟨rfl, rfl⟩, fun m => (by decide : 4 ≠ 2) m.1, rfl, ⟨rfl, rfl⟩, ?_⟩
  intro ok
  exact (ok.2.2.2.2 0 hit).2 2 (by decide) ⟨rfl, rfl⟩ |>.2 4
    (by decide) (by decide) 5 rfl ⟨rfl, rfl⟩

/-- Changing the input time, dropping protection, writing a dump, or
extending the declared range by one byte breaks this same witness. -/
theorem secretLifetimeControls : ∃ h : SecretLifetime,
    let rs := [DeclaredRange.mk 1 pageSize]
    h.Safe rs ∧
    ¬ SecretLifetime.Safe {h with firstInput := 1} rs ∧
    ¬ SecretLifetime.Safe {h with firstInput := 3} rs ∧
    ¬ SecretLifetime.Safe {h with locked := fun t p => t ≠ 3 ∧ h.locked t p} rs ∧
    ¬ SecretLifetime.Safe {h with backing := fun t p => if t = 3 then none else h.backing t p} rs ∧
    ¬ SecretLifetime.Safe {h with coreDump := fun t => t = 4} rs ∧
    ¬ h.Safe [⟨1, pageSize + 1⟩] := by
  refine ⟨moving, protectedMoving, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ok
    obtain ⟨t, early, done, _⟩ := (ok.2.2.2.2 0 hit).1
    exact (Nat.ne_of_lt (show t < 1 from early)) done.1
  · intro ok
    have late := ((ok.2.2.2.2 0 hit).2 2 (by decide) ⟨rfl, rfl⟩).1
    exact (by decide : ¬ 3 ≤ 2) late
  · intro ok
    exact (ok.resident hit (u := 3) (by decide) (by decide)).1.1 rfl
  · intro ok
    obtain ⟨frame, absent⟩ := (ok.resident hit (u := 3) (by decide) (by decide)).2
    have bad : none = some frame := absent
    cases bad
  · intro ok
    exact ok.2.2.2.1 4 (by decide) rfl
  · intro ok
    have next : DeclaredPage [⟨1, pageSize + 1⟩] 1 := ⟨_, .head _, by decide, by decide⟩
    obtain ⟨_, _, done, _⟩ := (ok.2.2.2.2 1 next).1
    exact (by decide : 1 ≠ 0) done.2

end OSWitness.Standard
end
