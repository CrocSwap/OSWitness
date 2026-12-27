/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Chip.El0Profile
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
public import IsaWitness.ModelIface.Arch.Export.UserChainWalk
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
open IsaWitness.ModelIface.Arch.L3A.Chain
namespace OSWitness.Standard.V1W11M
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

/-! Mapped state with the deployment profile registers. -/

/-- Four table pages and one read-only code page with ADD X0, X0, #0 at offset zero. -/
def word (p : Nat) : BitVec 64 :=
  if p = 0 then 0x1003 else if p = 1 then 0x2003 else if p = 2 then 0x3003
  else if p = 3 then 0x207c3 else if p = 32 then 0x91000000 else 0

def byte (x : Nat) : BitVec 8 :=
  if x % 4096 < 8 then (word (x / 4096)).extractLsb' (x % 4096 * 8) 8 else 0

def ram : List Nat := List.range 0x4000 ++ (List.range 4096).map (0x20000 + ·)

def stM : State :=
  let s := vheWitness (-1)
  { s with
    regs := { s.regs with bank_BitVec_64 := ((s.regs.bank_BitVec_64.set .MDSCR_EL1 0x1000#64).set
      .CTR_EL0 OSWitness.Generated.el0.ctr).set .CNTFRQ_EL0 OSWitness.Generated.el0.cntfrq }
    mem := ram.foldl (fun m x => m.insert x (byte x)) ∅ }


end OSWitness.Standard.V1W11M
