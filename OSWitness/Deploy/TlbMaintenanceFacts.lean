/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.TlbMaintenance

public section
namespace OSWitness.Deploy.TlbMaintenance
set_option autoImplicit false

theorem sat (n page : Nat) (b : UInt8) :
    let a : Use Nat := ⟨n, page, some page, none⟩
    let r : Retirement Nat := ⟨page, n, some (n+2), [b], [b], false, false, false⟩
    let u : Use Nat := ⟨n+1, page, none, some r⟩
    let z : Use Nat := ⟨n+3, page+1, some (page+1), none⟩
    Holds ⟨[a], [[u]], [z]⟩ := by
  simp [Holds, HostInterval.Throughout, Allowed]

theorem fal (n page : Nat) (b : UInt8) :
    let a : Use Nat := ⟨n, page, some page, none⟩
    let r : Retirement Nat := ⟨page, n, some (n+1), [b], [b], false, false, false⟩
    let u : Use Nat := ⟨n+2, page, none, some r⟩
    let z : Use Nat := ⟨n+3, page+1, some (page+1), none⟩
    ¬ Holds ⟨[a], [[u]], [z]⟩ := by
  simp [Holds, HostInterval.Throughout, Allowed]

theorem changedBytes (n page : Nat) (b c : UInt8) (diff : c ≠ b) :
    let r : Retirement Nat := ⟨page, n, none, [b], [c], false, false, false⟩
    ¬ Allowed ⟨n+1, page, none, some r⟩ := by
  simp [Allowed, diff]

end OSWitness.Deploy.TlbMaintenance
end
