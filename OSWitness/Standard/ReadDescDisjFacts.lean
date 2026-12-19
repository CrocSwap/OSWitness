/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.ReadDescDisj
public import IsaWitness.Cycle.Export.UserReadMapping

public section
namespace OSWitness.Standard.ReadDescDisj
open OSWitness.Deploy OSWitness.Deploy.ReadDescDisj
open IsaWitness.Std.Translate
open IsaWitness.Cycle.Export.UserReadMapping
set_option autoImplicit false

/-- With complete selections, the deployment relation covers every IW
read/walk pair, including those outside the executed instruction trace. -/
theorem throughout {h : RunHistory} {input : Inputs}
    (ok : Holds h input) (cover : Complete h input) :
    h.Throughout fun _ _ s => ReadDescDisjoint s := by
  refine ⟨ok.1, ?_⟩
  intro t p s hs x y c pa cfg rd
  obtain ⟨rx, wy⟩ := cover t p s hs
  obtain ⟨d, hd, safe⟩ := ok.2 t p s hs y (wy y c cfg)
  cases Option.some.inj (hd.symm.trans cfg)
  exact safe x (rx x pa rd) pa rd ⟨false, true, false, true⟩

/-- Reject an overlap using raw inputs, before constructing any witness.
No condition on the outcome of the walk is required. -/
theorem reject {h : RunHistory} {input : Inputs} {t p s x y c acc a i}
    (point : h.atPoint t p = some s)
    (rx : input.readable t p x) (wy : input.walk t p y)
    (cfg : cfgAt s y = some c) (desc : a ∈ (translate c (memOf s) acc y).reads)
    (offset : i < 8) (aliasPA : el0ReadPA? s x = some (a + i)) :
    ¬ Holds h input := by
  intro ok
  obtain ⟨d, hd, safe⟩ := ok.2 t p s point y wy
  cases Option.some.inj (hd.symm.trans cfg)
  exact safe x rx _ aliasPA acc a desc i offset rfl

end OSWitness.Standard.ReadDescDisj
end
