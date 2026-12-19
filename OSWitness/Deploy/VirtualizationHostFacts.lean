/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.VirtualizationHost

public section
namespace OSWitness.Deploy.VirtualizationHost
set_option autoImplicit false

theorem sat :
    let p : Bool → Mode := fun _ => .vhe
    Holds (fun _ => .el2) ⟨p, [p], p⟩ := by
  simp [Holds, HostInterval.Throughout]

theorem fal :
    let p : Bool → Mode := fun _ => .vhe
    ¬ Holds (fun cpu => if cpu then .el2 else .el1) ⟨p, [p], p⟩ := by
  dsimp only
  intro h
  exact Entry.noConfusion (h.1 false)

theorem lostSelection :
    let p : Bool → Mode := fun _ => .vhe
    ¬ Holds (fun _ => .el2) ⟨p, [fun cpu => if cpu then .nonVhe else .vhe], p⟩ := by
  dsimp only
  intro h
  exact Mode.noConfusion (h.2.2.1 _ List.mem_cons_self true)

end OSWitness.Deploy.VirtualizationHost
end
