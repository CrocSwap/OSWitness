/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.ChipSelection

public section
namespace OSWitness.Deploy
open OSWitness.Chip
open IsaWitness.Std (State)
set_option autoImplicit false
variable {a b : ChipAssumptions} {cpus : List Nat} {cpu : Nat} {s : State}

theorem ChipMatchesOn.self (ne : cpus ≠ []) (live : ∀ c ∈ cpus, ∃ t, a.onCore c t) :
    ChipMatchesOn a a cpus := ⟨ne, fun c mem => ⟨live c mem, fun _ => Iff.rfl⟩⟩

theorem ChipMatchesOn.transfer (h : ChipMatchesOn a b cpus) (mem : cpu ∈ cpus) :
    a.onCore cpu s ↔ b.onCore cpu s := (h.2 cpu mem).2 s

theorem chipSelectionSat (state : State) :
    ChipMatchesOn ⟨fun _ t => t = state⟩ ⟨fun _ t => t = state⟩ [0, 1] :=
  .self (by decide) (fun _ _ => ⟨state, rfl⟩)

theorem chipSelection_missing (mem : cpu ∈ cpus) (empty : ∀ t, ¬ a.onCore cpu t) :
    ¬ ChipMatchesOn a b cpus := by
  intro h
  obtain ⟨t, ht⟩ := (h.2 cpu mem).1
  exact empty t ht

theorem chipSelection_extra (mem : cpu ∈ cpus) (actual : a.onCore cpu s)
    (bad : ¬ b.onCore cpu s) : ¬ ChipMatchesOn a b cpus :=
  fun h => bad ((h.transfer mem).mp actual)

theorem chipSelectionFal (state : State) :
    ¬ ChipMatchesOn ⟨fun c t => c = 0 ∧ t = state⟩ ⟨fun _ t => t = state⟩ [0, 1] :=
  chipSelection_missing (cpu := 1) (by decide) (fun _ h => (by decide : 1 ≠ 0) h.1)

end OSWitness.Deploy
end
