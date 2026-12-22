/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.ResidencyFacts
public import OSWitness.Deploy.ResidencyChecks
public import OSWitness.Deploy.V1Defs
public import OSWitness.Deploy.MemoryBlockFacts
public import OSWitness.Deploy.CompactionFacts

public section
namespace OSWitness.Deploy.ResidencyExamples
set_option autoImplicit false

@[expose] def clean : ResidencySettings where
  compaction := .sampled 0 0
  numa := .sampled ⟨0, ["node0"]⟩ ⟨0, ["node0"]⟩
  ksm := .sampled ⟨0, 0, 0⟩ ⟨0, 0, 0⟩
  hotplug := .sampled ⟨[0, 2], [], 0, []⟩ ⟨[0, 2], [], 0, []⟩

theorem accepted :
    clean.CompactOK ∧ clean.NumaOK ∧ clean.KsmOK ∧ clean.HotplugOK :=
  ⟨rfl, rfl, rfl, memoryBlocksSat⟩

/-- Exercise the actual projections without selecting a run predicate. -/
theorem deployment_accepts {O : OSWitness.Contract.OSContract} (d : DeploymentConstraints O) :
    let x := { d with memory := { d.memory with residency := .native clean } }
    x.compactionOK ∧ x.numaOK ∧ x.ksmOK ∧ x.hotplugOK :=
  accepted

theorem deployment_rejects_unknown_host {O : OSWitness.Contract.OSContract}
    (d : DeploymentConstraints O) :
    let x := { d with memory := { d.memory with residency := .guest clean {} } }
    ¬ x.compactionOK ∧ ¬ x.numaOK ∧ ¬ x.ksmOK ∧ ¬ x.hotplugOK := by
  simp [DeploymentConstraints.compactionOK, DeploymentConstraints.numaOK,
    DeploymentConstraints.ksmOK, DeploymentConstraints.hotplugOK, ResidencyPolicy.Check,
    ResidencySettings.CompactOK, ResidencySettings.NumaOK, ResidencySettings.KsmOK,
    ResidencySettings.HotplugOK]

theorem compact_exit :
    ¬ ({ clean with compaction := .sampled 0 1 } : ResidencySettings).CompactOK := by
  simp [ResidencySettings.CompactOK]

theorem numa_extra_node :
    ¬ ({ clean with numa := .sampled ⟨0, ["node0", "node1"]⟩ ⟨0, ["node0"]⟩ } :
      ResidencySettings).NumaOK := by
  simp [ResidencySettings.NumaOK]

theorem ksm_sharing :
    ¬ ({ clean with ksm := .sampled ⟨0, 0, 0⟩ ⟨0, 0, 1⟩ } : ResidencySettings).KsmOK := by
  simp [ResidencySettings.KsmOK]

theorem hotplug_changed :
    ¬ ({ clean with hotplug := .sampled ⟨[0, 2], [], 0, []⟩ ⟨[0, 3], [], 0, []⟩ } :
      ResidencySettings).HotplugOK := memoryBlocksFal

theorem guest_unsupported :
    let g : ResidencySettings := { ksm := .unsupported }
    (ResidencyPolicy.guest g clean).Check ResidencySettings.KsmOK (fun s => s.ksm = .unsupported) ∧
    ¬ (ResidencyPolicy.guest g clean).Check ResidencySettings.KsmOK ResidencySettings.KsmOK := by
  refine ⟨⟨rfl, accepted.2.2.1⟩, ?_⟩
  intro ok
  cases ok.1

theorem v1_unreported (rule : ResidencySettings → Prop) :
    ¬ V1.v1Memory.residency.Check rule rule := fun h => h

/-- A passing endpoint test can hide a transient change on a locked page. -/
theorem compact_transient (page : Nat) :
    let p : Compaction Nat := ⟨0, [page], [], []⟩
    let c := HostInterval.mk p [{p with compactUnevictableAllowed := 1}] p
    (∀ n k h, (ResidencySettings.ofIntervals c n k h).CompactOK) ∧
    ¬ c.Throughout Compaction.Safe :=
  ⟨fun _ _ _ => rfl, compactionFal page⟩

end OSWitness.Deploy.ResidencyExamples
end
