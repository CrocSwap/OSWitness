/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Env

public section
namespace OSWitness.Deploy
open OSWitness.Contract
set_option autoImplicit false

private theorem rseq_dit {reg : Option RseqReg} {u v : UserSide}
    (h : RseqUpdate reg u v) : v.regs.dit = u.regs.dit := by
  cases reg with
  | none => exact congrArg (fun side => side.regs.dit) (show v = u from h)
  | some r =>
    have frame := h.2.2.2
    split at frame
    · split at frame
      · rcases frame with eq | eq <;> rw [eq] <;> rfl
      · rw [frame]
    · rw [frame]

/-- The rseq alternative can redirect the PC. All six alternatives
preserve the DIT field of the user register view. -/
theorem EnvStep.dit {O : OSContract} {k k' : O.K} {tid : O.Tid} {u v : UserSide}
    (step : EnvStep O k tid u k' v) : v.regs.dit = u.regs.dit := by
  rcases step with ⟨_, hv⟩ | ⟨_, hw⟩ | content | lazy | ⟨_, hr⟩ | ⟨_, hp⟩ | ⟨_, rfl⟩
  · rw [hv.1]
  · rw [hw.1]
  · rw [content.2.1]
  · rw [lazy.2.1]
  · exact rseq_dit hr
  · rw [hp.1]
  · rfl

end OSWitness.Deploy
end
