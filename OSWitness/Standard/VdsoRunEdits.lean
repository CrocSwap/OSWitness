/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.VdsoRunSample

@[expose] public noncomputable section
namespace OSWitness.Standard.VdsoRun
open OSWitness.Deploy OSWitness.Deploy.VdsoRun OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Keep all prior possibilities and supply one more raw invocation. -/
def extra (x : Invocation) : Inputs :=
  { sample with possible := fun t p v y => sample.possible t p v y ∨ y = x }

def one (s : Step) : Invocation := ⟨initial, [s]⟩

def lostSP (r : UserRegs) : UserRegs := { r with sp := ~~~r.sp }

def lostX19 (r : UserRegs) : UserRegs :=
  { r with gpr := fun j => if j = 19 then ~~~(r.gpr j) else r.gpr j }

def editV8 (r : UserRegs) (v : BitVec 128) : UserRegs :=
  { r with vlow := fun j => if j = 8 then v else r.vlow j }

def changeHigh (v : BitVec 128) : BitVec 128 :=
  BitVec.append (~~~(v.extractLsb' 64 64)) (v.extractLsb' 0 64)

/-- Edit the view only at the intermediate observation. -/
def middle (b : Option (BitVec 8)) : Inputs :=
  { sample with mapped := fun t p va =>
    match t, p with
    | 0, .intermediate 0 0 => if va = 0 then b else sample.mapped t p va
    | _, _ => sample.mapped t p va }

def addEntry (v : VA) : Inputs :=
  { sample with allowed := fun a => a = v ∨ sample.allowed a }

end OSWitness.Standard.VdsoRun
end
