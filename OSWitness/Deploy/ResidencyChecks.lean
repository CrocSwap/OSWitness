/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface

@[expose] public section
namespace OSWitness.Deploy
open OSWitness.Contract
set_option autoImplicit false

/-- Candidate bindings for the four Linux R1 rows. A virtualized deployment
using these rows requires independent evidence in both layers. -/
def DeploymentConstraints.compactionOK {O : OSContract} (d : DeploymentConstraints O) : Prop :=
  d.memory.residency.Check ResidencySettings.CompactOK ResidencySettings.CompactOK

def DeploymentConstraints.numaOK {O : OSContract} (d : DeploymentConstraints O) : Prop :=
  d.memory.residency.Check ResidencySettings.NumaOK ResidencySettings.NumaOK

def DeploymentConstraints.ksmOK {O : OSContract} (d : DeploymentConstraints O) : Prop :=
  d.memory.residency.Check ResidencySettings.KsmOK ResidencySettings.KsmOK

def DeploymentConstraints.hotplugOK {O : OSContract} (d : DeploymentConstraints O) : Prop :=
  d.memory.residency.Check ResidencySettings.HotplugOK ResidencySettings.HotplugOK

end OSWitness.Deploy
end
