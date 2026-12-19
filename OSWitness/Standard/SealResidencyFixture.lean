/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.SealResidency
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

@[expose] public noncomputable section
namespace OSWitness.Standard.SealResidency
open OSWitness.Machine OSWitness.Deploy OSWitness.Deploy.SealResidency
open IsaWitness.Std (State)
open IsaWitness.Std.Translate (Access)
open IsaWitness.ModelIface.Step.Export.UserMappedPage (start)
set_option autoImplicit false

/-- Synthetic four-level page tables with a replaceable last descriptor.
The same byte at offset 37 is available in either physical frame. -/
def cells (leaf : Nat) : List (Nat × BitVec 8) :=
  [(0,3),(1,16),(4096,3),(4097,32),(8192,3),(8193,48),
   (12288,BitVec.ofNat 8 leaf),(12289,BitVec.ofNat 8 (leaf / 256)),
   (12290,BitVec.ofNat 8 (leaf / 65536)),(131109,37),(135205,37)]

def machine (leaf : Nat) : State :=
  { start with mem := (cells leaf).foldl (fun m b => m.insert b.1 b.2) ∅ }

def lookupByte (leaf x : Nat) : Option (BitVec 8) :=
  (cells leaf).foldl (fun v b => if b.1 = x then some b.2 else v) none

def home : State := machine (32 * 4096 + 1859)
def moved : State := machine (33 * 4096 + 1859)
def absent : State := machine 0

/-- The launch and final states coincide for all choices of the intermediate state. -/
def history (middle : State) : RunHistory where
  run := {
    init := home.mem
    start := fun t => if t = 0 then some home else none
    states := fun t => if t = 0 then [home] else []
    output := ([], []) }
  between t n := if t = 0 ∧ n = 0 then [middle] else []

def read : Access := ⟨false, true, false, true⟩
def write : Access := ⟨false, false, true, true⟩
def fetch : Access := ⟨true, false, false, true⟩

def recorded : RunPoint → Bool
  | .start | .boundary 0 | .intermediate 0 0 => true
  | _ => false

/-- Raw observations. The middle may report no frame, a frame outside RAM,
or no access. None of the observations is constructed from a residency proof. -/
def records (frame : Option Nat) (ram demand : Bool) : Inputs where
  live t p vpn := t == 0 && recorded p && vpn == 0
  locked t p vpn := t == 0 && recorded p && vpn == 0
  frame _ p _ := match p with
    | .intermediate _ _ => frame
    | _ => some 32
  inRam _ p f := match p with
    | .intermediate _ _ => ram && (f == 32 || f == 33)
    | _ => f == 32
  access t p v a := t = 0 ∧ recorded p = true ∧ v = 37 ∧
    (a = read ∨ a = write ∨ a = fetch) ∧
    match p with
    | .intermediate _ _ => demand = true
    | _ => True

end OSWitness.Standard.SealResidency
end
