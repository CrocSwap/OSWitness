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

end OSWitness.Deploy.FrequencyPin
end
