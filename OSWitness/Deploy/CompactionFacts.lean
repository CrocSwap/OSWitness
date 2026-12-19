/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Compaction

public section
namespace OSWitness.Deploy
set_option autoImplicit false

theorem Compaction.endpoints {Page : Type} {h : HostInterval (Compaction Page)}
    (ok : h.Throughout Compaction.Safe) :
    h.launch.compactUnevictableAllowed = 0 ∧ h.finish.compactUnevictableAllowed = 0 :=
  ⟨ok.1.1, ok.2.2.1⟩

theorem compactionSat (page : Nat) :
    let p : Compaction Nat := ⟨0, [page], [page + 1], [page + 1]⟩
    (HostInterval.mk p [p] p).Throughout Compaction.Safe := by
  simp [HostInterval.Throughout, Compaction.Safe]

theorem compactionFal (page : Nat) :
    let p : Compaction Nat := ⟨0, [page], [], []⟩
    ¬ (HostInterval.mk p [{p with compactUnevictableAllowed := 1}] p).Throughout
      Compaction.Safe := by
  simp [HostInterval.Throughout, Compaction.Safe]

theorem compaction_isolation (page : Nat) :
    ¬ Compaction.Safe (⟨0, [page], [page], []⟩ : Compaction Nat) := by
  simp [Compaction.Safe]

theorem compaction_migration (page : Nat) :
    ¬ Compaction.Safe (⟨0, [page], [], [page]⟩ : Compaction Nat) := by
  simp [Compaction.Safe]

end OSWitness.Deploy
end
