/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NormalLeafFacts
public import OSWitness.Standard.NormalLeafSamples
public import OSWitness.Standard.NormalLeafHistory

public section
namespace OSWitness.Standard.NormalLeaf
open OSWitness.Deploy OSWitness.Deploy.NormalLeaf
set_option autoImplicit false

theorem accepts : Holds (history (edit 0x43)) control :=
  ⟨by decide +kernel, normalHistory⟩

/-- Identical valid samples and launch and exit states still permit a
counterexample to the run obligation. -/
theorem rejectsDevice : ¬ Holds (history (edit 0x4f)) control :=
  fun ok => deviceHistory ok.2

/-- A single CPU reporting an MTE variant fails even when the two
snapshots agree and every selected read is Normal. -/
theorem rejectsMte : ¬ Holds (history (edit 0x43))
    { control with pre := some (sample ["fp", "mte3"]), finish := some (sample ["fp", "mte3"]) } := by
  intro ok
  obtain ⟨a, _, ha, _, good, _⟩ := ok.endpoints
  cases ha
  have bad := CpuSample.noMte good (row := ["fp", "mte3"]) (by simp [sample])
    (token := "mte3") (by simp)
  have yes : ("mte3".toList.take 3 == ['m', 't', 'e']) = true := by decide +kernel
  rw [yes] at bad
  contradiction

theorem normalLeafSat : ∃ h : RunHistory, ∃ input : Inputs, Holds h input :=
  ⟨_, _, accepts⟩

theorem normalLeafFal : ∃ h : RunHistory, ∃ input : Inputs, ¬ Holds h input :=
  ⟨_, _, rejectsDevice⟩

end OSWitness.Standard.NormalLeaf
end
