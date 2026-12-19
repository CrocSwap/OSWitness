/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval

@[expose] public section
namespace OSWitness.Deploy.FirmwareFirst
set_option autoImplicit false

/-- NOFWFIRST. Classify every available RAS notification path by its
first handler, whether triggered or dormant. Include routes installed
dynamically and routes invisible to Linux. A static table inventory
alone does not supply the required complete history. -/
inductive Handler where
  | kernel | firmware
  deriving DecidableEq

structure Route where
  source : Nat
  firstHandler : Handler

def Holds (routes : HostInterval (List Route)) : Prop :=
  routes.Throughout fun active => ∀ r ∈ active, r.firstHandler = .kernel

end OSWitness.Deploy.FirmwareFirst
end
