/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
public import OSWitness.Generated.Profile

/-! Non-vacuity of deployment meanings. The negative states are counterexamples to
the predicates, without any claim that the deployment admits those states. -/
@[expose] public section
namespace OSWitness.DeployTies
open OSWitness.Contract OSWitness.Deploy ArmFull
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Retain the mapped witness registers. External debug does not observe RAM. -/
noncomputable def debugState (mem : Std.ExtHashMap Nat (BitVec 8)) : State :=
  let s := IsaWitness.ModelIface.Step.Export.UserMappedPage.start
  { s with
    mem := mem
    regs := { s.regs with bank_BitVec_64 := ((s.regs.bank_BitVec_64.set .MDSCR_EL1 0x1000#64).set
      .CTR_EL0 OSWitness.Generated.ctr).set .CNTFRQ_EL0 OSWitness.Generated.cntfrq } }

def leaf (pa : Nat) (af : Bool) : OSWitness.Machine.MapEntry :=
  ⟨pa, ⟨true, true, false⟩, ⟨0xff, 3, false⟩, af, false, none⟩

noncomputable def mapped (pa : Nat) (af : Bool) : UserSide :=
  ⟨(userSide (debugState ∅)).regs,
   fun va => if va = 0x20000 then some (leaf pa af) else none,
   fun va => if va = 0x20000 then some 0 else none⟩

end OSWitness.DeployTies
end
