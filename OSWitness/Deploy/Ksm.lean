/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval

@[expose] public section
namespace OSWitness.Deploy
set_option autoImplicit false

/-- The R1-KSM reader supplies run, pages_shared and pages_sharing.
Merges affecting live pages need independent evidence. Whether the caller
requested mergeable mappings is a separate caller obligation. -/
structure Ksm (Page : Type) where
  run : Nat
  pagesShared : Nat
  pagesSharing : Nat
  live : List Page
  merged : List Page

def Ksm.Safe {Page : Type} (p : Ksm Page) : Prop :=
  p.run = 0 ∧ p.pagesShared = 0 ∧ p.pagesSharing = 0 ∧
  ∀ page ∈ p.live, page ∉ p.merged

end OSWitness.Deploy
end
