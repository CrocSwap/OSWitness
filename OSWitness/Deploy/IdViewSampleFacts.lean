/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.IdViewSample

public section
namespace OSWitness.Deploy
open IsaWitness.Chip.GB10 (El0Profile)
set_option autoImplicit false

theorem idViewSampleSat (v : El0Profile) :
    IdViewSample [0, 1] v [(0, v), (1, v)] :=
  ⟨by decide, by decide, rfl⟩

theorem idViewSampleFal (v : El0Profile) :
    ¬ IdViewSample [0, 1] v [(0, v)] := by
  intro h
  have bad : 1 = 2 := congrArg List.length h.2.2
  contradiction

theorem idViewSample_duplicate (v : El0Profile) :
    ¬ IdViewSample [0, 0] v [(0, v), (0, v)] :=
  fun h => (by decide : ¬ ([0, 0] : List Nat).Nodup) h.2.1

theorem IdViewSample.reading {cpus : List Nat} {expected : El0Profile}
    {rows : List (Nat × El0Profile)} (h : IdViewSample cpus expected rows)
    (cpu : Nat) (v : El0Profile) :
    (cpu, v) ∈ rows ↔ cpu ∈ cpus ∧ v = expected := by
  rw [h.2.2, List.mem_map]
  constructor
  · rintro ⟨c, hc, eq⟩
    cases eq
    exact ⟨hc, rfl⟩
  · rintro ⟨hc, rfl⟩
    exact ⟨cpu, hc, rfl⟩

theorem idViewSample_mismatch {cpus : List Nat} {expected v : El0Profile}
    {rows : List (Nat × El0Profile)} {cpu : Nat}
    (mem : (cpu, v) ∈ rows) (different : v ≠ expected) :
    ¬ IdViewSample cpus expected rows :=
  fun h => different (((h.reading cpu v).mp mem).2)

end OSWitness.Deploy
end
