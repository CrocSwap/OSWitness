/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Machine.Views

@[expose] public noncomputable section
namespace OSWitness.Deploy.Mapping
open OSWitness.Machine IsaWitness.Std.Translate
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Independent deployment expectation for a virtual byte at one instant.
Permissions describe live access, distinct from the region ceiling. -/
structure Expected where
  byte : BitVec 8
  perms : OSWitness.Machine.Perms

/-- Separate translations avoid treating an execute-only byte as unreadable
and therefore outside the contract. The read result includes any AF update. -/
structure Observation where
  readPA : Option Nat
  fetchPA : Option Nat
  writable : Bool
  readByte : Option (BitVec 8)
  backing : Nat → Option (BitVec 8)

def observe (s : State) (va : VA) : Observation where
  readPA := el0ReadPA? s va
  fetchPA := el0FetchPA? s va
  writable := (el0Write? s va).isSome
  readByte := userMem s va
  backing := fun pa => s.mem[pa]?

def Observation.Accessible (o : Observation) : Prop :=
  o.readPA.isSome = true ∨ o.fetchPA.isSome = true

/-- Check both backing bytes when both translations succeed. The fetch
condition concerns the mapping, without an instruction execution claim. -/
def Observation.Matches (o : Observation) (e : Expected) : Prop :=
  e.perms = ⟨o.readPA.isSome, o.writable, o.fetchPA.isSome⟩ ∧
  (∀ p, o.readPA = some p → o.backing p = some e.byte ∧ o.readByte = some e.byte) ∧
  (∀ p, o.fetchPA = some p → o.backing p = some e.byte)

/-- The footprint is supplied independently of the partial expectation.
Absence of a translation imposes no residency obligation. -/
def AtState (foot : VA → Prop) (view : VA → Option Expected) (s : State) : Prop :=
  ∀ va, foot va → (observe s va).Accessible →
    ∃ e, view va = some e ∧ (observe s va).Matches e

end OSWitness.Deploy.Mapping
end
