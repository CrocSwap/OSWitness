/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Laws
public import OSWitness.Contract.Family.FaultsLaws
public import OSWitness.Contract.Family.ThreadsLaws
public import OSWitness.Contract.Family.LaunchLaws
public import OSWitness.Contract.Family.ProvidedLaws
/-!
# All laws and `OSInstance` (not spine: grows with the families)
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
set_option autoImplicit false

variable (O : OSContract)

structure OSContract.Laws : Prop extends OSContract.SpineLaws O where
  faultsByRegion : O.FaultsByRegion
  silentRseq : O.SilentRseq
  resumeKeys : O.ResumeKeys
  launchShape : O.LaunchShape

/-- An OS instance: a contract and all its laws. -/
structure OSInstance where
  contract : OSContract
  laws : contract.Laws

end OSWitness.Contract
end
