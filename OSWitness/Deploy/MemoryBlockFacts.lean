/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemoryBlocks

public section
namespace OSWitness.Deploy
set_option autoImplicit false

theorem MemoryBlocks.Endpoints.same {a b : MemoryBlocks} (h : a.Endpoints b) : a = b := by
  cases a
  cases b
  rcases h with ⟨⟨_, _, a₁, a₂, a₃⟩, ⟨_, _, b₁, b₂, b₃⟩, eq⟩
  simp only at a₁ a₂ a₃ b₁ b₂ b₃ eq
  simp only [a₁, a₂, a₃, b₁, b₂, b₃, eq]

theorem memoryBlocksSat :
    MemoryBlocks.Endpoints ⟨[0, 2], [], 0, []⟩ ⟨[0, 2], [], 0, []⟩ := by
  unfold MemoryBlocks.Endpoints MemoryBlocks.Acceptable
  decide

theorem memoryBlocksFal :
    ¬ MemoryBlocks.Endpoints ⟨[0, 2], [], 0, []⟩ ⟨[0, 3], [], 0, []⟩ :=
  fun h => (by decide : [0, 2] ≠ ([0, 3] : List Nat)) h.2.2

theorem memoryBlocks_empty : ¬ MemoryBlocks.Acceptable ⟨[], [], 0, []⟩ :=
  fun h => h.1 rfl

theorem memoryBlocks_offline : ¬ MemoryBlocks.Acceptable ⟨[0], [2], 0, []⟩ :=
  fun h => List.cons_ne_nil _ _ h.2.2.1

theorem memoryBlocks_token (t : String) : ¬ MemoryBlocks.Acceptable ⟨[0], [], 0, [t]⟩ :=
  fun h => List.cons_ne_nil _ _ h.2.2.2.2

end OSWitness.Deploy
end
