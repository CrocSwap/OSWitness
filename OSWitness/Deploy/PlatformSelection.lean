/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.ChipAgreement
public import OSWitness.Deploy.IdViewUse

@[expose] public section
namespace OSWitness.Deploy
open OSWitness.Contract OSWitness.Chip
open IsaWitness.Chip.GB10 (El0Profile)
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The CPU indices and views are those visible to the deployed OS.
In a guest these are virtual CPUs. Nothing here identifies their hosts. -/
structure PlatformSelection where
  cpus : List Nat
  isolated : Bool
  reference : ChipAssumptions
  expected : IdView

/-- Two ordered EL0 sweeps. No feature function is read by the probe. -/
structure IdViewReadings where
  launch : List (Nat × El0Profile)
  finish : List (Nat × El0Profile)

def PlatformSelection.readingsOK (p : PlatformSelection) (r : IdViewReadings) : Prop :=
  let v : El0Profile := ⟨p.expected.ctr, p.expected.dczid, p.expected.cntfrq⟩
  IdViewSample p.cpus v r.launch ∧ IdViewSample p.cpus v r.finish

/-- Require an inhabited chip match at every selected CPU. Anchor the
expected full view in the reference model independently of the readings.
The deployment already supplies agreement. -/
def PlatformSelection.Matches {O : OSContract} (p : PlatformSelection)
    (d : DeploymentConstraints O) : Prop :=
  PlacementMatches d.placement p.cpus p.isolated ∧
  ChipMatchesOn d.chip p.reference p.cpus ∧
  ∃ c ∈ p.cpus, ∃ s, p.reference.onCore c s ∧ idViewOf s = p.expected

/-- The full view follows from the chosen chip, anchor and agreement,
even without any sampled rows. Physical attribution remains external. -/
theorem PlatformSelection.Matches.view {O : OSContract} {p : PlatformSelection}
    {d : DeploymentConstraints O} (h : p.Matches d)
    {c : Nat} {s : State} (mem : c ∈ d.placement.cpus) (onCpu : d.chip.onCore c s) :
    idViewOf s = p.expected := by
  obtain ⟨placement, chip, ref, selected, base, anchor, known⟩ := h
  exact (d.view_eq placement chip ((placement.2.1 c).mp mem) selected onCpu anchor).trans known

theorem PlatformSelection.Matches.sampled {O : OSContract} {p : PlatformSelection}
    {d : DeploymentConstraints O} (h : p.Matches d)
    {r : IdViewReadings} (ok : p.readingsOK r)
    {c : Nat} {s : State} (mem : c ∈ d.placement.cpus) (onCpu : d.chip.onCore c s) :
    let v : El0Profile := ⟨(idViewOf s).ctr, (idViewOf s).dczid, (idViewOf s).cntfrq⟩
    (c, v) ∈ r.launch ∧ (c, v) ∈ r.finish := by
  have selected := (h.1.2.1 c).mp mem
  rw [h.view mem onCpu]
  exact ⟨(ok.1.reading c _).mpr ⟨selected, rfl⟩, (ok.2.reading c _).mpr ⟨selected, rfl⟩⟩

end OSWitness.Deploy
end
