/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.FirmwareFirst

public section
namespace OSWitness.Deploy.FirmwareFirst
set_option autoImplicit false

theorem sat (src : Nat) :
    let k : Route := ⟨src, .kernel⟩
    Holds ⟨[k], [[k, ⟨src+1, .kernel⟩]], [k]⟩ := by
  simp [Holds, HostInterval.Throughout]

theorem fal (src : Nat) :
    let k : Route := ⟨src, .kernel⟩
    ¬ Holds ⟨[k], [[k, ⟨src+1, .firmware⟩]], [k]⟩ := by
  simp [Holds, HostInterval.Throughout]

end OSWitness.Deploy.FirmwareFirst
end
