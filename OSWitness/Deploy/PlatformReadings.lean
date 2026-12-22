/- SPDX-License-Identifier: Apache-2.0 -/
module

@[expose] public section
namespace OSWitness.Deploy
set_option autoImplicit false

/-- A missing probe does not establish absence of a facility. -/
inductive PlatformReadings (α : Type) where
  | unknown
  | unsupported
  | sampled (launch finish : α)

/-- A host report must be supplied separately for a guest. Guest-visible
registers, CPU numbering and firmware tables need not match the host. -/
inductive PlatformLayers (α : Type) where
  | native (host : α)
  | guest (localOS host : α)

def PlatformLayers.host {α : Type} : PlatformLayers α → α
  | .native h | .guest _ h => h

def PlatformLayers.visible {α : Type} : PlatformLayers α → α
  | .native h | .guest h _ => h

/-- The pinned Linux VHE reader validates the boot UUID format, kernel
release, signature, boot options, overrides, CPU census and KVM registration.
Store its normalized outputs with the capability choice for each physical
CPU. Passing these checks is indirect evidence, never a read of HCR. -/
structure VheReport where
  bootId : String
  cmdline : String
  kernelMatches : Bool
  bootOptionsOK : Bool
  kvmRegistered : Bool
  online : List Nat
  midrs : List (Nat × Nat)

structure VheProfile where
  midrs : List (Nat × Nat)
  implemented : Nat → Option Bool

def VheReport.Acceptable (p : VheProfile) (r : VheReport) : Prop :=
  r.bootId ≠ "" ∧ r.cmdline ≠ "" ∧ r.kernelMatches = true ∧
  r.bootOptionsOK = true ∧ r.kvmRegistered = true ∧
  r.online ≠ [] ∧ r.online.Nodup ∧ r.midrs = p.midrs ∧
  r.online = p.midrs.map Prod.fst ∧ ∀ cpu ∈ r.online, p.implemented cpu = some true

/-- Only the host can supply the boot evidence. A native EL1 deployment
without VHE needs a different rule. Neither case establishes stage-2 safety. -/
def VheProfile.hostOK (p : VheProfile)
    (reports : PlatformLayers (PlatformReadings VheReport)) : Prop :=
  match reports.host with
  | .sampled a b => a.Acceptable p ∧ a = b
  | _ => False

/-- Normalized Linux NOFWFIRST reader input. The reader supplies the
sorted table and driver listings, separately from the device census. -/
structure FirmwareInventory where
  tables : List String
  dynamic : List String
  driver : List String
  devices : List String
  firmware : List String

/-- Compare ASCII sysfs names without relying on opaque string primitives. -/
def FirmwareInventory.normalized (name : String) := name.toList.map Char.toUpper

def FirmwareInventory.Clear (r : FirmwareInventory) : Prop :=
  (∀ name ∈ ["APIC", "FACP", "DSDT"], name ∈ r.tables) ∧
  (∀ name ∈ r.tables ++ r.dynamic,
    ¬ "HEST".toList <+: normalized name ∧ ¬ "SDEI".toList <+: normalized name) ∧
  (∀ name ∈ ["bind", "unbind", "uevent"], name ∈ r.driver) ∧
  (∀ name ∈ r.driver, name ∈ ["bind", "unbind", "uevent", "module"]) ∧
  r.devices ≠ [] ∧
  (∀ name ∈ r.devices, ¬ "GHES".toList <:+: normalized name ∧ ¬ "SDEI".toList <:+: normalized name) ∧
  "sdei" ∉ r.firmware

def FirmwareInventory.endpoints : PlatformReadings FirmwareInventory → Prop
  | .sampled a b => a.Clear ∧ b.Clear ∧ a.tables = b.tables ∧
      a.dynamic = b.dynamic ∧ a.driver = b.driver
  | _ => False

/-- Lack of ACPI support or of architectural RAS does not certify this
Linux check. Hidden routes and changes between samples remain possible. -/
def FirmwareInventory.noFwFirst
    (reports : PlatformLayers (PlatformReadings FirmwareInventory)) : Prop :=
  endpoints reports.visible ∧ endpoints reports.host

end OSWitness.Deploy
end
