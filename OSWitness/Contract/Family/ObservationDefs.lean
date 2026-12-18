/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Event

@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
set_option autoImplicit false

/-! ## The observer -/

/-- Two call results are indistinguishable at the user boundary. -/
def ObsEqResult {K : Type} : CallResult K → CallResult K → Prop
  | .done e u, .done e' u' => e = e' ∧ ∀ va, InBuffers e.writes va → u'.mem va = u.mem va
  | .block key, .block key' => key = key'
  | .restart kind ws u, .restart kind' ws' u' =>
      kind = kind' ∧ ws = ws' ∧ ∀ va, InBuffers ws va → u'.mem va = u.mem va
  | .terminal t, .terminal t' => t = t'
  | _, _ => False

variable (O : OSContract)

/-- Two call inputs that agree except in residency and in content outside `bs`. -/
def SameOutsideRes {K Tid : Type} (sp : AddrSpaceSpec K) (bs : List Buffer)
    (i i' : CallInput K Tid) : Prop :=
  i'.args = i.args ∧ i'.tid = i.tid ∧ i'.user.regs = i.user.regs ∧ i'.user.map = i.user.map ∧
    (∃ st lz, i'.k = sp.setResidency i.k st lz) ∧
    ∀ va, InBuffers bs va → sp.content i'.k i'.user va = sp.content i.k i.user va

/-- Observably equal results whose post-states may differ in residency. -/
def ObsEqRes {K : Type} (sp : AddrSpaceSpec K) : CallResult K → CallResult K → Prop
  | .done e u, .done e' u' => e'.ret = e.ret ∧ e'.writes = e.writes ∧ e'.mapEdits = e.mapEdits ∧
      e'.ssbs = e.ssbs ∧ (∃ st lz, e'.k' = sp.setResidency e.k' st lz) ∧
      ∀ va, InBuffers e.writes va → u'.mem va = u.mem va
  | .block key, .block key' => key = key'
  | .restart kind ws u, .restart kind' ws' u' =>
      kind = kind' ∧ ws = ws' ∧ ∀ va, InBuffers ws va → u'.mem va = u.mem va
  | .terminal t, .terminal t' => t = t'
  | _, _ => False

/-- A row is noninterfering up to residency, relative to its declared reads. -/
def RowNIRes {K Tid : Type} (sp : AddrSpaceSpec K) (row : CallRow K Tid)
    (reads : (Fin 6 → BitVec 64) → List Buffer) : Prop :=
  ∀ i i', SameOutsideRes sp (reads i.args) i i' → ∀ r, row i r → ∃ r', row i' r' ∧ ObsEqRes sp r r'

open Classical in
/-- The user side for the second run: `u'`'s bytes in `ws`, the second run's elsewhere. -/
def transplant (base : UserSide) (regs : UserRegs) (ws : List Buffer) (u' : UserSide) : UserSide :=
  { regs := regs, map := base.map, mem := fun va => if InBuffers ws va then u'.mem va else base.mem va }

end OSWitness.Contract
end
