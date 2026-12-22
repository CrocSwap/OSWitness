/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemoryBlocks

@[expose] public section
namespace OSWitness.Deploy
set_option autoImplicit false

/-- Declared values at launch and exit for one control in one OS.
An absent facility differs from a failed read. Neither supplies readings
for a Linux rule. A different profile can explicitly require absence. -/
inductive MemoryControl (α : Type) where
  | unknown
  | unsupported
  | sampled (launch finish : α)

structure NumaSettings where
  balancing : Nat
  nodes : List String

structure KsmSettings where
  run : Nat
  pagesShared : Nat
  pagesSharing : Nat

/-- The four controls are independently observable. Unavailable controls
must not be filled with zeros or inferred from the selected CPU. -/
structure ResidencySettings where
  compaction : MemoryControl Nat := .unknown
  numa : MemoryControl NumaSettings := .unknown
  ksm : MemoryControl KsmSettings := .unknown
  hotplug : MemoryControl MemoryBlocks := .unknown

/-- These are endpoint checks only. Attribution of samples to the right
kernel and run, and coverage between samples, remain external obligations. -/
def ResidencySettings.CompactOK (s : ResidencySettings) : Prop :=
  s.compaction = .sampled 0 0

def ResidencySettings.NumaOK (s : ResidencySettings) : Prop :=
  s.numa = .sampled ⟨0, ["node0"]⟩ ⟨0, ["node0"]⟩

def ResidencySettings.KsmOK (s : ResidencySettings) : Prop :=
  s.ksm = .sampled ⟨0, 0, 0⟩ ⟨0, 0, 0⟩

def ResidencySettings.HotplugOK (s : ResidencySettings) : Prop :=
  match s.hotplug with
  | .sampled a b => a.Endpoints b
  | _ => False

/-- A guest's backing pages are also subject to its host's policy.
Keep both declarations even when one layer is entirely unobserved. -/
inductive ResidencyPolicy where
  | unspecified
  | native (host : ResidencySettings)
  | guest (localOS host : ResidencySettings)

/-- Apply a selected rule independently to each OS. Profiles can use
different rules at the two layers. This supplies no stage-2 mapping fact. -/
def ResidencyPolicy.Check (p : ResidencyPolicy)
    (hostRule guestRule : ResidencySettings → Prop) : Prop :=
  match p with
  | .unspecified => False
  | .native host => hostRule host
  | .guest localOS host => guestRule localOS ∧ hostRule host

end OSWitness.Deploy
end
