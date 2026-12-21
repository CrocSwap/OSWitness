/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.FrequencyPin

public section
namespace OSWitness.Deploy.FrequencyPin
set_option autoImplicit false

theorem sat (n : Nat) :
    let p : Unit → Clock := fun _ => ⟨true, false, false, n+1, n+1, n+1, false⟩
    Holds (fun _ => n+1) ⟨p, [p], p⟩ := by
  simp [Holds, HostInterval.Throughout, Pinned]

theorem fal (n : Nat) :
    let p : Unit → Clock := fun _ => ⟨true, false, false, n+1, n+1, n+1, false⟩
    ¬ Holds (fun _ => n+1) ⟨p, [fun u => {p u with delivered := n}], p⟩ := by
  simp [Holds, HostInterval.Throughout, Pinned]

theorem throttle (n : Nat) :
    ¬ Pinned n ⟨true, false, false, n, n, n, true⟩ := by
  simp [Pinned]


theorem constant_of_holds {CPU : Type} [Nonempty CPU] {n : CPU → Nat}
    {h : HostInterval (CPU → Clock)} (hp : Holds n h) : ConstantForRun n h := by
  have takePoint (p : CPU → Clock) (a : ∀ c, Pinned (n c) (p c)) :
      ∀ c, 0 < n c ∧ (p c).delivered = n c :=
    fun c => ⟨(a c).1, (a c).2.2.2.2.2.2.1⟩
  exact ⟨takePoint _ hp.1, fun p m => takePoint p (hp.2.1 p m), takePoint _ hp.2.2⟩

theorem gb10_constant {CPU : Type} [Nonempty CPU] {n : CPU → Nat}
    {h : HostInterval (CPU → Cppc)} (hp : GB10 n h) :
    ConstantForRun (fun cpu => n cpu * 1000) (clocksOf h) :=
  constant_of_holds hp.1

theorem gb10_sat :
    let p : Unit → Cppc := fun _ =>
      ⟨⟨true, false, false, 2808 * 1000, 2808 * 1000, 2808 * 1000, false⟩, true, false, 0⟩
    GB10 (fun _ => 2808) ⟨p, [p], p⟩ := by
  simp only [GB10, Holds, clocksOf, HostInterval.Throughout, Pinned]
  simp

theorem gb10_transient_limit :
    let p : Unit → Cppc := fun _ =>
      ⟨⟨true, false, false, 3900 * 1000, 3900 * 1000, 3900 * 1000, false⟩, true, false, 0⟩
    ¬ GB10 (fun _ => 3900) ⟨p, [fun u => {p u with perfLimited := 1}], p⟩ := by
  simp only [GB10, HostInterval.Throughout]
  simp

end OSWitness.Deploy.FrequencyPin
end
