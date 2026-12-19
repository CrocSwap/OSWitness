/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval

@[expose] public section
namespace OSWitness.Deploy.FirmwareEL3
set_option autoImplicit false

/-- FIRMWARE-EL3. External per-CPU profile. Lengths count architectural
vector quanta. The profile and decoded fields require firmware attestation. -/
structure Profile where
  gcs : Bool
  sme : Bool
  s1pie : Bool
  s1poe : Bool
  linuxVL : Nat

structure Fields where
  haveEL3 : Bool
  ns : Bool
  gcsEn : Bool
  esm : Bool
  piEn : Bool
  rw : Bool
  hxEn : Bool
  ez : Bool
  allowedVL : Nat
  speNonsecure : Bool

/-- GB10 E1 through E7. speNonsecure is the externally decoded ownership
from NSPB and NSPBE. RME exclusion is a separate obligation. -/
def Required (p : Profile) (f : Fields) : Prop :=
  (f.haveEL3 = true ∧ f.ns = true) ∧
  (p.gcs = false → f.gcsEn = false) ∧
  ((p.sme = false → f.esm = false) ∧
    (p.s1pie = false → p.s1poe = false → f.piEn = false)) ∧
  f.rw = true ∧ f.hxEn = true ∧
  (f.ez = true ∧ 0 < p.linuxVL ∧ p.linuxVL ≤ f.allowedVL) ∧
  f.speNonsecure = true

structure Observation where
  fields : Fields
  updated : Bool
  reconfigured : Bool

/-- Apply to every CPU for the boot. Include every update or reconfiguration
event even if its effects are later undone. No EL3 execution is inferred. -/
def Holds (p : Profile) (h : HostInterval Observation) : Prop :=
  Required p h.launch.fields ∧ h.Throughout fun o =>
    o.fields = h.launch.fields ∧ o.updated = false ∧ o.reconfigured = false

end OSWitness.Deploy.FirmwareEL3
end
