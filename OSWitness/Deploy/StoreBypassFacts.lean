/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.StoreBypass

public section
namespace OSWitness.Deploy.StoreBypass
set_option autoImplicit false

theorem sat (tid addr : Nat) :
    let p : Observation := ⟨[⟨tid, [⟨addr, [addr+1]⟩], false⟩], []⟩
    Holds ⟨p, [p], p⟩ := by
  simp [Holds, HostInterval.Throughout, Safe]

theorem fal (tid addr : Nat) :
    let p : Observation := ⟨[⟨tid, [⟨addr, []⟩], false⟩], []⟩
    let q : Step := ⟨tid+1, [⟨addr, [addr]⟩], false⟩
    ¬ Holds ⟨p, [{p with steps := q :: p.steps}], p⟩ := by
  simp [Holds, HostInterval.Throughout, Safe]

theorem write (tid : Nat) : ¬ Safe ⟨[⟨tid, [], true⟩], []⟩ := by simp [Safe]
theorem code (pc : Nat) : ¬ Safe ⟨[], [pc]⟩ := by simp [Safe]

end OSWitness.Deploy.StoreBypass
end
