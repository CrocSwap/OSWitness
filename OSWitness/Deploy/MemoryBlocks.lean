/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace OSWitness.Deploy
set_option autoImplicit false

/-- Linux reports online block IDs in numeric order. The reader rejects
any other state and any prohibited command-line token before returning
its online list and CmaTotal. The caller supplies a complete census. -/
structure MemoryBlocks where
  online : List Nat
  notOnline : List Nat
  cmaKiB : Nat
  prohibitedTokens : List String

def MemoryBlocks.Acceptable (p : MemoryBlocks) : Prop :=
  p.online ≠ [] ∧ p.online.Pairwise (· < ·) ∧ p.notOnline = [] ∧
  p.cmaKiB = 0 ∧ p.prohibitedTokens = []

def MemoryBlocks.Endpoints (a b : MemoryBlocks) : Prop :=
  a.Acceptable ∧ b.Acceptable ∧ a.online = b.online

end OSWitness.Deploy
end
