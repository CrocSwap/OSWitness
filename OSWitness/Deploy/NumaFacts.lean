/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Numa

public section
namespace OSWitness.Deploy
set_option autoImplicit false

theorem Numa.endpoints {Page : Type} {h : HostInterval (Numa Page)}
    (ok : h.Throughout Numa.Safe) :
    h.launch.balancing = 0 ∧ h.launch.nodes = ["node0"] ∧
    h.finish.balancing = 0 ∧ h.finish.nodes = ["node0"] :=
  ⟨ok.1.1, ok.1.2.1, ok.2.2.1, ok.2.2.2.1⟩

theorem numaSat (page : Nat) :
    let p : Numa Nat := ⟨0, ["node0"], [page], [page+1], [page+1]⟩
    (HostInterval.mk p [p] p).Throughout Numa.Safe := by
  simp [HostInterval.Throughout, Numa.Safe]

theorem numaFal (page : Nat) :
    let p : Numa Nat := ⟨0, ["node0"], [page], [], []⟩
    ¬ (HostInterval.mk p [{p with nodes := ["node0", "node1"]}] p).Throughout Numa.Safe := by
  simp [HostInterval.Throughout, Numa.Safe]

theorem numa_balancing (page : Nat) :
    ¬ Numa.Safe (⟨1, ["node0"], [page], [], []⟩ : Numa Nat) := by
  simp [Numa.Safe]

theorem numa_hint (page : Nat) :
    ¬ Numa.Safe (⟨0, ["node0"], [page], [page], []⟩ : Numa Nat) := by
  simp [Numa.Safe]

theorem numa_migration (page : Nat) :
    ¬ Numa.Safe (⟨0, ["node0"], [page], [], [page]⟩ : Numa Nat) := by
  simp [Numa.Safe]

end OSWitness.Deploy
end
