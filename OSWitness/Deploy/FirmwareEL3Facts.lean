/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.FirmwareEL3

public section
namespace OSWitness.Deploy.FirmwareEL3
set_option autoImplicit false

theorem sat (n : Nat) :
    let p : Profile := ⟨false, false, false, false, n+1⟩
    let f : Fields := ⟨true, true, false, false, false, true, true, true, n+1, true⟩
    let a : Observation := ⟨f, false, false⟩
    Holds p ⟨a, [a], a⟩ := by
  simp [Holds, HostInterval.Throughout, Required]

theorem fal (n : Nat) :
    let p : Profile := ⟨false, false, false, false, n+1⟩
    let f : Fields := ⟨true, false, false, false, false, true, true, true, n+1, true⟩
    let a : Observation := ⟨f, false, false⟩
    ¬ Holds p ⟨a, [a], a⟩ := by
  simp [Holds, Required]

theorem update (p : Profile) (f : Fields) :
    let a : Observation := ⟨f, false, false⟩
    ¬ Holds p ⟨a, [{a with updated := true}], a⟩ := by
  simp [Holds, HostInterval.Throughout]

end OSWitness.Deploy.FirmwareEL3
end
