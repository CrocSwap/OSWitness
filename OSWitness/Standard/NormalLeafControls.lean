/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.NormalLeafWalk

public section
namespace OSWitness.Standard.NormalLeaf
open OSWitness.Deploy OSWitness.Deploy.NormalLeaf OSWitness.Machine
open IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Export.UserMappedPage
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

theorem endpoints : el0ReadPA? start 0 = some 131072 ∧ ReadAt start 0 := by
  have hit : probe start (memOf start) 0 = some (131072, false) := by
    rw [start_mem]
    decide +kernel
  exact ⟨(classify hit).1, (classify hit).2.mpr rfl⟩

/-- Bit 56 is set. The remap at the tagged address changes PA but retains AttrIndx 0. -/
theorem remapped : el0ReadPA? (edit 0x43) tag = some 135168 ∧ ReadAt (edit 0x43) tag := by
  have hit : probe (edit 0x43) (memOf (edit 0x43)) tag = some (135168, false) := by
    rw [edited]
    decide +kernel
  exact ⟨(classify hit).1, (classify hit).2.mpr rfl⟩

/-- Switching just AttrIndx to 3 preserves read translation but selects Device. -/
theorem deviceRead : el0ReadPA? (edit 0x4f) tag = some 135168 ∧ ¬ ReadAt (edit 0x4f) tag := by
  have hit : probe (edit 0x4f) (memOf (edit 0x4f)) tag = some (135168, true) := by
    rw [edited]
    decide +kernel
  exact ⟨(classify hit).1, fun ok => Bool.noConfusion ((classify hit).2.mp ok)⟩

end OSWitness.Standard.NormalLeaf
end
