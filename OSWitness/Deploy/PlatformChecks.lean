/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.PlatformSelection
public import OSWitness.Deploy.PlatformReadings

@[expose] public section
namespace OSWitness.Deploy
open OSWitness.Contract
set_option autoImplicit false

/-- Reports from one OS. A missing helper result cannot supply an ID sweep. -/
structure PlatformReport where
  ids : Option IdViewReadings := none
  vhe : PlatformReadings VheReport := .unknown
  firmware : PlatformReadings FirmwareInventory := .unknown

def PlatformLayers.map {α β : Type} (f : α → β) : PlatformLayers α → PlatformLayers β
  | .native h => .native (f h)
  | .guest g h => .guest (f g) (f h)

/-- IDVIEW uses the CPUs seen by the process. The hardware boot profile
instead refers to the physical host, never to the guest CPU set. -/
def PlatformSelection.idViewOK {O : OSContract} (p : PlatformSelection)
    (d : DeploymentConstraints O) (reports : PlatformLayers PlatformReport) : Prop :=
  p.Matches d ∧ ∃ rows, reports.visible.ids = some rows ∧ p.readingsOK rows

/-- The three Linux rules on a single choice of layers. These checks
neither select the execution regime nor prove that the reports came
from the deployment. In particular a host VHE report does not authorize
VHE instructions in a guest or discharge its stage-2 obligations. -/
structure LinuxPlatformChecks {O : OSContract} (d : DeploymentConstraints O)
    (p : PlatformSelection) (boot : VheProfile) (reports : PlatformLayers PlatformReport) : Prop where
  idView : p.idViewOK d reports
  vhe : boot.hostOK (reports.map PlatformReport.vhe)
  noFwFirst : FirmwareInventory.noFwFirst (reports.map PlatformReport.firmware)

end OSWitness.Deploy
end
