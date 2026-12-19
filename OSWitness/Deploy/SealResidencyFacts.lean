/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.SealResidency

public section
namespace OSWitness.Deploy.SealResidency
open OSWitness.Machine IsaWitness.Std.Translate
open IsaWitness.Std (State)
set_option autoImplicit false
variable {h : RunHistory} {input : Inputs} {tid i n vpn : Nat} {s : State}
    {pos : RunPoint} {va : VA} {a : Access}

theorem Holds.start (ok : Holds h input) (hs : h.run.start tid = some s) :
    AtState input tid .start s :=
  ok.2.2.2 tid .start s hs

theorem Holds.boundary (ok : Holds h input) (hs : (h.run.states tid)[i]? = some s) :
    AtState input tid (.boundary i) s :=
  ok.2.2.2 tid (.boundary i) s hs

theorem Holds.intermediate (ok : Holds h input) (hs : (h.between tid n)[i]? = some s) :
    AtState input tid (.intermediate n i) s :=
  ok.2.2.2 tid (.intermediate n i) s hs

/-- No access premise is needed to obtain the physical RAM frame. -/
theorem Holds.resident (ok : Holds h input) (hs : h.atPoint tid pos = some s)
    (sel : Selected input tid pos vpn) :
    ∃ pfn, input.frame tid pos vpn = some pfn ∧ input.inRam tid pos pfn = true := by
  obtain ⟨p, hp, hr, _⟩ := ok.2.2.2 tid pos s hs vpn sel
  exact ⟨p, hp, hr⟩

theorem Holds.accessFrame (ok : Holds h input) (hs : h.atPoint tid pos = some s)
    (sel : Selected input tid pos (page va)) (use : input.access tid pos va a) :
    ∃ pfn, input.frame tid pos (page va) = some pfn ∧ input.inRam tid pos pfn = true ∧
      backing s va a = some (pfn * 4096 + va.toNat % 4096) := by
  obtain ⟨p, hp, hr, ha⟩ := ok.2.2.2 tid pos s hs _ sel
  exact ⟨p, hp, hr, ha va a rfl use⟩

/-- A missing translation at a selected attempt invalidates the raw history,
including when the deployment still reports a frame in RAM. -/
theorem missing (hs : h.atPoint tid pos = some s) (sel : Selected input tid pos (page va))
    (use : input.access tid pos va a) (gap : backing s va a = none) : ¬ Holds h input := by
  intro ok
  obtain ⟨_, _, _, hp⟩ := ok.accessFrame hs sel use
  rw [gap] at hp
  contradiction

theorem notInRam (hs : h.atPoint tid pos = some s) (sel : Selected input tid pos vpn)
    (gap : ∀ pfn, input.frame tid pos vpn = some pfn → input.inRam tid pos pfn = false) :
    ¬ Holds h input := by
  intro ok
  obtain ⟨p, hp, hr⟩ := ok.resident hs sel
  rw [gap p hp] at hr
  contradiction

theorem dangling (use : input.access tid pos va a) (gap : h.atPoint tid pos = none) :
    ¬ Holds h input := by
  intro ok
  obtain ⟨_, hs⟩ := ok.2.1 tid pos (.inr ⟨va, a, use⟩)
  rw [gap] at hs
  contradiction

theorem noDemand (empty : ∀ tid pos va a, ¬ input.access tid pos va a) : ¬ Holds h input := by
  rintro ⟨⟨tid, pos, _, va, a, _, _, use, _⟩, _⟩
  exact empty tid pos va a use

end OSWitness.Deploy.SealResidency
end
