/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval
public import OSWitness.Deploy.MemoryBlocks

@[expose] public section
namespace OSWitness.Deploy
set_option autoImplicit false

/-- At each event the caller identifies the live pages and their backing
blocks, including the old location of any page being moved. The Linux
reader supplies only the endpoint census. -/
structure Hotplug (Page : Type) where
  census : MemoryBlocks
  live : List Page
  block : Page → Nat
  offlined : List Nat
  cma : List Page
  contiguous : List Page
  softOffline : List Page
  memoryFailure : List Page

def Hotplug.Protected {Page : Type} (p : Hotplug Page) : Prop :=
  ∀ page ∈ p.live, p.block page ∈ p.census.online ∧
    p.block page ∉ p.census.notOnline ∧ p.block page ∉ p.offlined ∧
    page ∉ p.cma ∧ page ∉ p.contiguous ∧
    page ∉ p.softOffline ∧ page ∉ p.memoryFailure

def Hotplug.Safe {Page : Type} (h : HostInterval (Hotplug Page)) : Prop :=
  h.launch.census.Endpoints h.finish.census ∧ h.Throughout Hotplug.Protected

end OSWitness.Deploy
end
