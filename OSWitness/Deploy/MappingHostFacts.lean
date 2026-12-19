/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MappingHost

public section
namespace OSWitness.Deploy.Mapping
set_option autoImplicit false
variable {pin : Upload} {pre finish : Option KernelSample}
  {c : Contract} {h : RunHistory}

theorem Evidence.pins (ok : Evidence pin pre finish c h) :
    ∃ a b, pre = some a ∧ finish = some b ∧ a.upload = pin ∧ b.upload = pin ∧
      a.boot = b.boot := by
  have good := ok.1
  cases pre <;> cases finish <;> simp [sampled, KernelSample.check] at good
  exact ⟨_, _, rfl, rfl, good.1.1.1.1, good.1.2.1.1, good.2⟩

/-- Host samples leave the mapping obligation intact. -/
theorem evidence_iff (passed : sampled pin pre finish = true) :
    Evidence pin pre finish c h ↔ Holds c h :=
  ⟨fun ok => ok.2, fun ok => ⟨passed, ok⟩⟩

end OSWitness.Deploy.Mapping
end
