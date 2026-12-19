/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.NoResidualFacts
public import OSWitness.Standard.NoResidualEdits

public section
namespace OSWitness.Standard.NoResidualSample
open OSWitness.Machine OSWitness.Deploy OSWitness.Deploy.NoResidual
open IsaWitness.ModelIface.Step.Export.UserMappedPage
open IsaWitness.ModelIface.Model (AccessDescriptor)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

theorem editedMem (l m u : BitVec 8) : memOf (edit l m u) = fun a =>
    if a = 0x3006 then u else if a = 0x3001 then m else
    if a = 0x3000 then l else (lookup a).getD 0 := by
  funext a
  change (((start.mem.insert 0x3000 l).insert 0x3001 m).insert 0x3006 u).getD a 0 = _
  rw [Std.ExtHashMap.getD_eq_getD_getElem?]
  simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq]
  rw [← Std.ExtHashMap.get?_eq_getElem?, start_get]
  simp only [eq_comm (a := a)]
  split <;> first | rfl | split <;> first | rfl | split <;> rfl

theorem observed {s : State} {rs : List Residual} {fault : Bool}
    (obs : observe s (memOf s) = some (rs, fault)) : AtFetch s ↔ rs = [] := by
  unfold observe at obs
  cases hc : cfgAt s s.regs._PC <;> cases ha : ifetchAcc s <;>
    rw [hc,ha] at obs <;> try contradiction
  have e := (Prod.mk.inj (Option.some.inj obs)).1
  exact ⟨fun clean => e.symm.trans (noResidualExact clean hc ha),
    fun hr => ⟨_,_,hc,ha,e.trans hr⟩⟩

end OSWitness.Standard.NoResidualSample
end
