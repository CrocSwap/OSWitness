/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.NoResidualFacts
public import OSWitness.Standard.NoResidualObserve

public section
namespace OSWitness.Standard.NoResidualSample
open OSWitness.Machine OSWitness.Deploy OSWitness.Deploy.NoResidual
open IsaWitness.ModelIface.Step.Export.UserMappedPage
open IsaWitness.ModelIface.Model (AccessDescriptor)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

theorem deviceResidual : observe device (memOf device) = some ([.instrDevice], true) := by
  unfold device
  rw [editedMem]
  decide +kernel

theorem afResidual :
    observe (denied false) (memOf (denied false)) = some ([.afUpdateOnFault], true) := by
  unfold denied
  rw [editedMem]
  decide +kernel

theorem permissionOnly :
    observe (denied true) (memOf (denied true)) = some ([], true) := by
  unfold denied
  rw [editedMem]
  decide +kernel

/-- The dirty constructor is live on an unaligned data write. -/
theorem dirtyResidual :
    (translate config (memOf dirty) ⟨false,false,true,false⟩ 0).residuals =
      [.dbUpdateOnFault] := by
  unfold dirty
  rw [editedMem]
  decide +kernel

end OSWitness.Standard.NoResidualSample
end
