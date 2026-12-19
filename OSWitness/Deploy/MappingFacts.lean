/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MappingLaw

public section
namespace OSWitness.Deploy.Mapping
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false
variable {c : Contract} {h : RunHistory} {tid i n : Nat} {s : State}

theorem Holds.start (ok : Holds c h) (hs : h.run.start tid = some s) :
    AtState c.foot (c.view tid .start) s :=
  ok.2.2 tid .start s hs

theorem Holds.boundary (ok : Holds c h) (hs : (h.run.states tid)[i]? = some s) :
    AtState c.foot (c.view tid (.boundary i)) s :=
  ok.2.2 tid (.boundary i) s hs

theorem Holds.intermediate (ok : Holds c h) (hs : (h.between tid n)[i]? = some s) :
    AtState c.foot (c.view tid (.intermediate n i)) s :=
  ok.2.2 tid (.intermediate n i) s hs

theorem Holds.launchMatch (ok : Holds c h) :
    ∃ t state va e, h.run.start t = some state ∧ c.foot va ∧
      (observe state va).Accessible ∧ c.view t .start va = some e ∧
      (observe state va).Matches e := by
  obtain ⟨t, state, va, hs, hf, ha⟩ := ok.1
  obtain ⟨e, hv, hm⟩ := ok.start hs va hf ha
  exact ⟨t, state, va, e, hs, hf, ha, hv, hm⟩

end OSWitness.Deploy.Mapping
end
