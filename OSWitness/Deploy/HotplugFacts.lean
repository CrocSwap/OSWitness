/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Hotplug
public import OSWitness.Deploy.MemoryBlockFacts

public section
namespace OSWitness.Deploy
set_option autoImplicit false

theorem Hotplug.same_census {Page : Type} {h : HostInterval (Hotplug Page)}
    (ok : Hotplug.Safe h) : h.launch.census = h.finish.census := ok.1.same

theorem hotplugSat (a : MemoryBlocks) (ok : a.Acceptable) (b : Nat) (mem : b ∈ a.online) :
    let p : Hotplug Nat := ⟨a, [1], fun _ => b, [], [], [], [], []⟩
    Hotplug.Safe ⟨p, [p], p⟩ := by
  have protectedPage : Hotplug.Protected
      (⟨a, [1], fun _ => b, [], [], [], [], []⟩ : Hotplug Nat) := by
    simp [Hotplug.Protected, mem, ok.2.2.1]
  exact ⟨⟨ok, ok, rfl⟩, protectedPage, fun _ h => (List.mem_singleton.mp h).symm ▸ protectedPage,
    protectedPage⟩

/-- Equal, entirely online endpoints with one of the live pages moved
by CMA between them. No change of block status is required. -/
theorem hotplugFal (a : MemoryBlocks) (b : Nat) :
    let p : Hotplug Nat := ⟨a, [1], fun _ => b, [], [], [], [], []⟩
    ¬ Hotplug.Safe ⟨p, [{p with cma := [1]}], p⟩ := by
  intro p h
  have bad := h.2.2.1 {p with cma := [1]} (.head _) 1 (.head _)
  exact bad.2.2.2.1 (.head _)

theorem hotplug_offlined (a : MemoryBlocks) (b : Nat) :
    let p : Hotplug Nat := ⟨a, [1], fun _ => b, [], [], [], [], []⟩
    ¬ Hotplug.Safe ⟨p, [{p with offlined := [b]}], p⟩ := by
  intro p h
  have bad := h.2.2.1 {p with offlined := [b]} (.head _) 1 (.head _)
  exact bad.2.2.1 (.head _)

end OSWitness.Deploy
end
