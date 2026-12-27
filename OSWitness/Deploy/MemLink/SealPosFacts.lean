/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.SealPos
@[expose] public noncomputable section
namespace OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.MemLink
set_option autoImplicit false

theorem sealPos_spec : SealPosSpec := by
  intro P r x n h
  unfold sealPos at h
  split at h
  · rename_i hx; cases h; exact Classical.choose_spec hx
  · cases h

theorem sealPos_unique : SealPosUnique := by
  intro P r x n m hn hm; rw [hn] at hm; cases hm; rfl

end OSWitness.Deploy.MemLink
end
