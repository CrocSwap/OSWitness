/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.TlbMaintenance

public section
namespace OSWitness.Deploy.TlbMaintenance
set_option autoImplicit false

theorem sat (n page : Nat) (b : UInt8) :
    let a : Use Nat := ⟨n, page, some page, none⟩
    let r : Retirement Nat := ⟨page, n+1, some (n+3), [b], [b], false, false, false⟩
    let u : Use Nat := ⟨n+2, page, none, some r⟩
    let z : Use Nat := ⟨n+4, page+1, some (page+1), none⟩
    Holds ⟨[a], [[u]], [z]⟩ := by
  simp [Holds, HostInterval.Throughout, Allowed]

theorem fal (n page : Nat) (b : UInt8) :
    let a : Use Nat := ⟨n, page, some page, none⟩
    let r : Retirement Nat := ⟨page, n+1, some (n+2), [b], [b], false, false, false⟩
    let u : Use Nat := ⟨n+3, page, none, some r⟩
    let z : Use Nat := ⟨n+4, page+1, some (page+1), none⟩
    ¬ Holds ⟨[a], [[u]], [z]⟩ := by
  simp [Holds, HostInterval.Throughout, Allowed]

theorem changedBytes (n page : Nat) (b c : UInt8) (diff : c ≠ b) :
    let r : Retirement Nat := ⟨page, n, none, [b], [c], false, false, false⟩
    ¬ Allowed ⟨n+1, page, none, some r⟩ := by
  simp [Allowed, diff]

theorem remap (n : Nat) (b c : UInt8) :
    let r : Retirement Bool := ⟨false, n, none, [b], [b], false, false, false⟩
    let u : Use Bool := ⟨n+1, false, some true, some r⟩
    Allowed u ∧ (SameRead u (fun page => some [if page then c else b]) ↔ c = b) := by
  simp [SameRead, Allowed]

end OSWitness.Deploy.TlbMaintenance
end
