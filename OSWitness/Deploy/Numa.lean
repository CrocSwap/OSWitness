/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval

@[expose] public section
namespace OSWitness.Deploy
set_option autoImplicit false

/-- R1-NUMABAL reads the balancing knob and node directory names.
The last three lists require the caller's page and event history. -/
structure Numa (Page : Type) where
  balancing : Nat
  nodes : List String
  live : List Page
  hintFaults : List Page
  migrated : List Page

def Numa.Safe {Page : Type} (p : Numa Page) : Prop :=
  p.balancing = 0 ∧ p.nodes = ["node0"] ∧
  ∀ page ∈ p.live, page ∉ p.hintFaults ∧ page ∉ p.migrated

end OSWitness.Deploy
end
