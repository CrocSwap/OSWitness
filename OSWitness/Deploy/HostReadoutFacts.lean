/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostReadout

public section
namespace OSWitness.Deploy.HostReadout
set_option autoImplicit false

theorem sat (id : Nat) :
    let a : Capability := ⟨.root, .thermalOrFan, true⟩
    let b : Capability := ⟨.supervisor, .electrical, true⟩
    let c : Capability := ⟨.other id, .staticLimit, false⟩
    Holds ⟨[a], [[a,b,c]], [b]⟩ := by
  simp [Holds, HostInterval.Throughout, Safe]

theorem fal (id : Nat) (k : Channel)
    (hk : k ∈ [Channel.clockOrThrottle, .thermalOrFan, .electrical]) :
    let a : Capability := ⟨.root, k, true⟩
    ¬ Holds ⟨[a], [[a, {a with reader := .other id}]], [a]⟩ := by
  dsimp only
  intro h
  have bad := h.2.1 _ (by exact List.mem_cons_self) ⟨.other id, k, true⟩ (by simp) rfl hk
  simp at bad

end OSWitness.Deploy.HostReadout
end
