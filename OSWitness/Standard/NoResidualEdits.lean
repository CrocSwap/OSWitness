/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.NoResidualSamples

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

/-- Three bytes of the final descriptor in the IW mapped-page fixture.
The output address, the PC and the rest of the memory stay fixed. -/
def edit (lo mid hi : BitVec 8) : State :=
  { start with mem :=
    ((start.mem.insert 0x3000 lo).insert 0x3001 mid).insert 0x3006 hi }

/-- Select the Device MAIR entry and retain execute permission. -/
def device : State := edit 0x4f 0x07 0

/-- Deny instruction fetch via UXN, with AF clear or set. -/
def denied (af : Bool) : State := edit 0x43 (if af then 0x07 else 0x03) 0x40

/-- DBM set on a Device mapping for the unaligned data control. -/
def dirty : State := edit 0xcf 0x07 0x08

/-- Record the actual residuals and whether IW offers a permission fault. -/
def observe (s : State) (m : IsaWitness.Std.Translate.PhysMem) : Option (List Residual × Bool) :=
  match cfgAt s s.regs._PC, ifetchAcc s with
  | some c, some acc =>
    let r := translate c m (accessOf acc true) s.regs._PC
    some (r.residuals, r.alts.any fun a => match a.outcome with
      | .fault .permission _ => true
      | _ => false)
  | _, _ => none

end OSWitness.Standard.NoResidualSample
end
