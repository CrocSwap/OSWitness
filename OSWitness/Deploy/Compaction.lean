/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval

@[expose] public section
namespace OSWitness.Deploy
set_option autoImplicit false

/-- Only the sysctl is sampled by R1-COMPACT. The deployment supplies
its locked pages and the pages isolated or migrated by compaction. The setting alone does not give
`Safe`: Linux does not mark every locked file page as unevictable, and compaction may move those. -/
structure Compaction (Page : Type) where
  compactUnevictableAllowed : Nat
  locked : List Page
  isolated : List Page
  migrated : List Page

def Compaction.Safe {Page : Type} (p : Compaction Page) : Prop :=
  p.compactUnevictableAllowed = 0 ∧
  ∀ page ∈ p.locked, page ∉ p.isolated ∧ page ∉ p.migrated

end OSWitness.Deploy
end
