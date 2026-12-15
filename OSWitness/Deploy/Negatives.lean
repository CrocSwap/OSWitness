/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Env
public import OSWitness.Contract.Negatives
/-!
# Non-vacuity of the named external effects (DESIGN §13 A-F11, A-F2). Shape lemmas only.
-/
@[expose] public section
namespace OSWitness.Deploy
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable {O : OSContract}

/-- (a): a vvar update never changes a user register. -/
theorem vvar_keeps_regs {k : O.K} {u u' : UserSide} (h : VvarUpdate O k u u') :
    u'.regs = u.regs := h.1

/-- No named external effect changes X0. -/
theorem env_keeps_x0 {k k' : O.K} {tid : O.Tid} {u u' : UserSide} (h : EnvStep O k tid u k' u') :
    u'.regs.gpr 0 = u.regs.gpr 0 := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | h | h | ⟨-, h⟩
  · rw [h.1]
  · rw [h.1]
  · rw [h.1]
  · rw [h.1]
  · exact rseq_keeps_x0 h

end OSWitness.Deploy
end
