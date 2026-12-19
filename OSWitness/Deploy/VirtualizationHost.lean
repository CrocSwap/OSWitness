/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval

@[expose] public section
namespace OSWitness.Deploy.VirtualizationHost
set_option autoImplicit false

/-- VHE. CPU ranges over every CPU of the machine, including CPUs omitted
by endpoint scheduling. Supply actual boot entry levels and the host mode
selected per CPU through the run. KVM registration is only indirect evidence.
No claim about SCR_EL3 or about guest context switches. -/
inductive Entry where
  | el1 | el2 | other
  deriving DecidableEq

inductive Mode where
  | vhe | nonVhe
  deriving DecidableEq

def Holds {CPU : Type} [Nonempty CPU] (boot : CPU → Entry) (host : HostInterval (CPU → Mode)) : Prop :=
  (∀ cpu, boot cpu = .el2) ∧
  host.Throughout fun selection => ∀ cpu, selection cpu = .vhe

end OSWitness.Deploy.VirtualizationHost
end
