/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NormalLeaf
public import OSWitness.Deploy.NormalLeafReadFacts

public section
namespace OSWitness.Deploy.NormalLeaf
set_option autoImplicit false

theorem CpuSample.noMte {s : CpuSample} (ok : s.check = true)
    {row : List String} (cpu : row ∈ s.features) {token : String} (feature : token ∈ row) :
    (token.toList.take 3 == ['m', 't', 'e']) = false := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at ok
  exact ok.2 row cpu token feature

theorem Holds.endpoints {h : RunHistory} {i : Inputs} (ok : Holds h i) :
    ∃ a b, i.pre = some a ∧ i.finish = some b ∧ a.check = true ∧ b.check = true ∧
      ∀ row, row ∈ a.features ↔ row ∈ b.features := by
  have cpus := ok.1
  cases hp : i.pre <;> cases hf : i.finish <;>
    simp [cpuSamples, hp, hf, List.all_eq_true] at cpus
  exact ⟨_, _, rfl, rfl, cpus.1.1.1, cpus.1.1.2, fun row => ⟨cpus.1.2 row, cpus.2 row⟩⟩

theorem holds_iff {h : RunHistory} {i : Inputs}
    (ok : cpuSamples i.pre i.finish = true) : Holds h i ↔ Reads h i.selected :=
  ⟨fun good => good.2, fun reads => ⟨ok, reads⟩⟩

end OSWitness.Deploy.NormalLeaf
end
