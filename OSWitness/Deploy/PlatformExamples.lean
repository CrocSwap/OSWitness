/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.PlatformChecks
public import OSWitness.Deploy.ChipPair
public import OSWitness.Deploy.PlacementFacts

public section
namespace OSWitness.Deploy.PlatformExamples
open OSWitness.Contract OSWitness.Chip
open IsaWitness.Chip.GB10 (El0Profile)
open IsaWitness.Std (State)
set_option autoImplicit false

/-- A selected one-core view can be used for either physical or virtual IDs. -/
theorem selection_sat {O : OSContract} (d : DeploymentConstraints O)
    (cpu : Nat) (iso : Bool) (cpus : d.placement.cpus = [cpu])
    (isolation : d.placement.isolated = iso)
    (s : State) (here : d.chip.onCore cpu s) :
    let v := idViewOf s
    let rows : List (Nat × El0Profile) := [(cpu, ⟨v.ctr, v.dczid, v.cntfrq⟩)]
    let sweep := IdViewSweep.mk (.complete [cpu]) rows (.complete [cpu])
    let p : PlatformSelection := ⟨[cpu], iso, d.chip, v⟩
    p.idViewOK d (.guest { ids := some ⟨sweep, sweep⟩ } {}) := by
  have nonempty : [cpu] ≠ [] := List.cons_ne_nil _ _
  have chip : ChipMatchesOn d.chip d.chip [cpu] := by
    apply ChipMatchesOn.self nonempty
    intro i hi
    exact List.mem_singleton.mp hi ▸ (show ∃ t, d.chip.onCore cpu t from ⟨s, here⟩)
  exact ⟨⟨⟨by rw [cpus]; exact nonempty, fun _ => by rw [cpus], isolation⟩,
    chip, cpu, .head _, s, here, rfl⟩, _, rfl,
    ⟨rfl, ⟨nonempty, by simp, rfl⟩, rfl⟩, ⟨rfl, ⟨nonempty, by simp, rfl⟩, rfl⟩⟩

theorem selection_rejects_empty {O : OSContract} {d : DeploymentConstraints O}
    {p : PlatformSelection} (empty : p.cpus = []) : ¬ p.Matches d :=
  fun h => h.2.1.1 empty

theorem selection_rejects_disagreement {O : OSContract} {d : DeploymentConstraints O}
    {p : PlatformSelection} (bad : ¬ p.reference.AgreeOn p.cpus) : ¬ p.Matches d :=
  fun h => bad (d.reference_agrees h.1 h.2.1)

theorem missing_exit (p : PlatformSelection) (s : IdViewSweep) :
    ¬ p.readingsOK ⟨s, { s with rows := [] }⟩ := by
  intro h
  have eq := h.2.2.1.2.2
  exact h.2.2.1.1 (List.map_eq_nil_iff.mp eq.symm)

theorem changed_online (p : PlatformSelection) (r : IdViewReadings)
    (differentOnline : r.finish.before.online ≠ r.finish.after.online) :
    ¬ p.readingsOK r := by
  intro h
  exact differentOnline (congrArg CpuCensus.online (h.2.1.trans h.2.2.2.symm))

@[expose] def host : VheReport :=
  ⟨"00000000-0000-0000-0000-000000000001", "quiet", true, true, true, [3], [(3, 17)]⟩

theorem vhe_sat :
    (VheProfile.mk [(3, 17)] (fun _ => some true)).hostOK
      (.guest .unsupported (.sampled host host)) := by
  exact ⟨⟨by decide, by decide, rfl, rfl, rfl, by decide, by decide, rfl, rfl,
    fun _ _ => rfl⟩, rfl⟩

theorem guest_cannot_supply_host (p : VheProfile) :
    ¬ p.hostOK (.guest (.sampled host host) .unknown) := fun h => h

theorem no_vhe (cap : Option Bool) (absent : cap ≠ some true) :
    ¬ (VheProfile.mk [(3, 17)] (fun _ => cap)).hostOK (.native (.sampled host host)) :=
  fun h => absent (h.1.2.2.2.2.2.2.2.2.2 3 (.head _))

theorem changed_boot (p : VheProfile) :
    ¬ p.hostOK (.native (.sampled host {host with bootId := "different"})) :=
  fun h => (by decide : host.bootId ≠ "different") (congrArg VheReport.bootId h.2)

@[expose] def census : FirmwareInventory :=
  ⟨["APIC", "DSDT", "FACP"], [], ["bind", "uevent", "unbind"], ["timer"], []⟩

theorem firmware_clear : census.Clear := by
  simp [FirmwareInventory.Clear, census] <;> decide +kernel

theorem firmware_sat :
    FirmwareInventory.noFwFirst (.native (.sampled census census)) :=
  let ok := And.intro firmware_clear (And.intro firmware_clear
    (And.intro (Eq.refl census.tables) (And.intro (Eq.refl census.dynamic) (Eq.refl census.driver))))
  ⟨ok, ok⟩

theorem firmware_guest_hidden_host :
    ¬ FirmwareInventory.noFwFirst (.guest (.sampled census census) .unknown) :=
  fun h => h.2

theorem firmware_dynamic :
    ¬ ({census with dynamic := ["hest1"]} : FirmwareInventory).Clear := by
  intro h
  have bad := (h.2.1 "hest1" (by simp [census])).1
  exact bad (by decide +kernel)

theorem mismatched_layers (g h : PlatformReport) (m : ResidencySettings) :
    ¬ (PlatformLayers.guest g h).SameLayers (.native m) := fun bad => bad

theorem guest_layers (g h : PlatformReport) (a b : ResidencySettings) :
    (PlatformLayers.guest g h).SameLayers (.guest a b) := trivial

end OSWitness.Deploy.PlatformExamples
end
