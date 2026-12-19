/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.VdsoRun
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

@[expose] public noncomputable section
namespace OSWitness.Standard.VdsoRun
open OSWitness.Deploy OSWitness.Deploy.VdsoRun OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.ModelIface.Step.Export.UserMappedPage (start)
set_option autoImplicit false

/-- Synthetic NOP, RET, and a separate supervisor call slot. -/
def bytes : List (BitVec 8) :=
  [31,32,3,213,192,3,95,214,1,0,0,212]

/-- Use the mapped-page fixture's EL0 setup with a short synthetic text. -/
def cells : List (Nat × BitVec 8) :=
  [(0,3),(1,16),(4096,3),(4097,32),(8192,3),(8193,48),
   (12288,67),(12289,7),(12290,2)] ++ (bytes.zipIdx 131072).map Prod.swap

def live : State :=
  { start with mem := cells.foldl (fun m p => m.insert p.1 p.2) ∅ }

def cell (x : Nat) : Option (BitVec 8) :=
  cells.foldl (fun old p => if p.1 = x then some p.2 else old) none

/-- A launch, an intermediate point and a boundary. The evidence is synthetic,
not a claim that the instruction sequence executed on a host. -/
def history : RunHistory where
  run := {
    init := live.mem
    start := fun t => if t = 0 then some live else none
    states := fun t => if t = 0 then [live] else []
    output := ([], []) }
  between t n := if t = 0 ∧ n = 0 then [live] else []

def initial : UserRegs := { userRegs live with pc := 0 }
def nop : Step := ⟨0, 0xd503201f, [], false, none⟩
def ret (r : UserRegs) : Step := ⟨4, 0xd65f03c0, [], true, some r⟩
def returning (r : UserRegs) : Invocation := ⟨initial, [nop, ret r]⟩
def partialCall : Invocation := ⟨initial, [nop]⟩

def sample : Inputs where
  base := 0
  image := bytes
  trampoline := 8
  allowed v := v = 0
  mapped _ _ v := bytes[v.toNat]?
  possible _ _ _ x := x = partialCall ∨ x = returning initial

end OSWitness.Standard.VdsoRun
end
