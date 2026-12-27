/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.CutSnapshotDefs

public section
namespace OSWitness.Deploy.MemLink.Snapshot
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

theorem read_lower (r : Capture) (s : State) : read (lower r s) = r := by
  cases r
  simp [read, lower, userRegs, IsaWitness.Std.UserView.projRegs, funext_iff]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    simp
  all_goals ext j hj <;> simp [hj] <;> omega

theorem high {r : Capture} {s : State} (i : Fin 32) :
    ((lower r s).regs._Z[i]).extractLsb' 128 1920 = s.regs._Z[i].extractLsb' 128 1920 := by
  simp [lower]
  rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
  simp

theorem alias {s : State} {owner : Nat → Option Nat} {a b : ByteClaim} {pa : Nat}
    (ha : Binds s owner a pa) (hb : Binds s owner b pa) :
    a.value = b.value ∧ a.owner = b.owner := by
  obtain ⟨_, _, _, ma, oa⟩ := ha
  obtain ⟨_, _, _, mb, ob⟩ := hb
  exact ⟨Option.some.inj (ma.symm.trans mb), Option.some.inj (oa.symm.trans ob)⟩

/-- Every claimed byte must resolve at its actual translation. -/
theorem present {s : State} {owner : Nat → Option Nat} {cs : List ByteClaim}
    (h : CoveredBytes s owner cs) {c : ByteClaim} (hc : c ∈ cs)
    {e : MapEntry} (hm : userMap s c.va = some e) :
    s.mem.get? e.pa = some c.value ∧ owner e.pa = some c.owner := by
  obtain ⟨p, f, hf, rfl, hb, ho⟩ := h c hc
  cases Option.some.inj (hf.symm.trans hm)
  exact ⟨hb, ho⟩

end OSWitness.Deploy.MemLink.Snapshot
