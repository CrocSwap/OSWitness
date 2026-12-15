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
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | h | h | ⟨-, h⟩ | ⟨-, h⟩
  · rw [h.1]
  · rw [h.1]
  · rw [h.2.1]
  · rw [h.2.1]
  · exact rseq_keeps_x0 h
  · rw [h.1]

/-- A-F7: a peer never writes a byte of this thread's own footprint that is not a sync location,
when footprints are disjoint. -/
theorem peer_not_in_own (h : O.FootprintsDisjoint) {k : O.K} {tid : O.Tid} {u u' : UserSide}
    {va : VA} (p : O.PeerWrite k tid u u') (own : O.threads.footprint k tid va) :
    u'.mem va = u.mem va := by
  apply Classical.byContradiction; intro ne
  rcases p.2.2 va ne with hs | ⟨tid', hne, hf⟩
  · exact h.2 k tid va hs own
  · exact h.1 k tid tid' va (Ne.symm hne) own hf

end OSWitness.Deploy
end
