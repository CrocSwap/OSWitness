/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.NoResidualMapped
public import OSWitness.Standard.NoResidualControls

public section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Deploy OSWitness.Deploy.NoResidual
open IsaWitness.ModelIface.Step.Export.UserMappedPage
open IsaWitness.Std (State)
set_option autoImplicit false

namespace NoResidualSample

/-- A permission fault without a residual is an acceptable selected attempt. -/
theorem faultAccepted : Holds (sample (denied true) start) attempts :=
  accepted rfl rfl ((observed permissionOnly).mpr rfl) mapped.1

theorem deviceRejected : ¬ Holds (sample device start) attempts := by
  intro law
  have bad := (observed deviceResidual).mp
    (noResidualIntermediate (tid := 0) (n := 0) (i := 0) (va := 0)
      (s := device) law ⟨rfl,rfl,.inr (.inl rfl)⟩ rfl)
  contradiction

theorem resumeRejected : ¬ Holds (sample start (denied false)) attempts := by
  intro law
  have bad := (observed afResidual).mp
    (noResidualBoundary (tid := 0) (i := 0) (va := 0)
      (s := denied false) law ⟨rfl,rfl,.inr (.inr (.inl rfl))⟩ rfl)
  contradiction

/-- Even fixing the entire boundary run and the raw selection leaves
the intermediate state relevant to the verdict. -/
theorem transient :
    (sample start start).run = (sample device start).run ∧
    Holds (sample start start) attempts ∧ ¬ Holds (sample device start) attempts :=
  ⟨rfl,positive,deviceRejected⟩

/-- Selecting only launch misses the transient. Completeness remains OPEN. -/
theorem omitted : Holds (sample device start)
    ⟨fun tid pos va => tid = 0 ∧ pos = .start ∧ va = 0⟩ := by
  refine ⟨⟨0,.start,0,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · rintro tid pos va ⟨rfl,rfl,rfl⟩
    exact ⟨start,rfl,rfl⟩
  · intro tid n hn
    exact ite_eq_right fun he => Nat.not_lt_zero _ (he.2 ▸ hn)
  · rintro tid pos s hs ⟨rfl,rfl,_⟩
    exact Option.some.inj (show some start = some s from hs) ▸ mapped.1

theorem emptyRejected (h : RunHistory) : ¬ Holds h ⟨fun _ _ _ => False⟩ := by
  rintro ⟨⟨_,_,_,bad⟩,_⟩
  exact bad

theorem absentRejected :
    ¬ Holds (sample start start)
      ⟨fun tid pos va => tid = 0 ∧ pos = .intermediate 0 1 ∧ va = 0⟩ := by
  intro law
  obtain ⟨s,hs,_⟩ := law.2.1 0 (.intermediate 0 1) 0 ⟨rfl,rfl,rfl⟩
  change none = some s at hs
  contradiction

end NoResidualSample

open NoResidualSample

theorem noResidualSat : ∃ h : RunHistory, ∃ input : Inputs, Holds h input :=
  ⟨sample (denied true) start, attempts, faultAccepted⟩

theorem noResidualFal : ∃ h : RunHistory, ∃ input : Inputs, ¬ Holds h input :=
  ⟨sample device start, attempts, deviceRejected⟩

end OSWitness.Standard
end
