/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.NoResidual
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

@[expose] public noncomputable section
namespace OSWitness.Standard.NoResidualSample
open OSWitness.Machine OSWitness.Deploy OSWitness.Deploy.NoResidual
open IsaWitness.ModelIface.Step.Export.UserMappedPage
open IsaWitness.ModelIface.Model (AccessDescriptor)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

/-- The descriptor comes from the IW fetch constructor at the mapped state. -/
def request : AccessDescriptor := (ifetchAcc start).get (by decide +kernel)

/-- One selected launch and two user boundaries. The first boundary models
a resumption. The additional point tests intervening remaps. -/
def sample (middle resumed : State) : RunHistory where
  run := {
    init := start.mem
    start := fun tid => if tid = 0 then some start else none
    states := fun tid => if tid = 0 then [resumed,start] else []
    output := ([], []) }
  between tid n := if tid = 0 ∧ n = 0 then [middle] else []

def attempts : Inputs where
  selected tid pos va := tid = 0 ∧ va = 0 ∧
    (pos = .start ∨ pos = .intermediate 0 0 ∨ pos = .boundary 0 ∨ pos = .boundary 1)

end OSWitness.Standard.NoResidualSample
end
