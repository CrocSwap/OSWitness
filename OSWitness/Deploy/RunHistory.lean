/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Machine.MultiCore

@[expose] public noncomputable section
namespace OSWitness.Deploy
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- A position within one hardware thread. Intermediate states are indexed
by the count of completed boundaries and a local sequence number. -/
inductive RunPoint where
  | start
  | boundary (index : Nat)
  | intermediate (completed index : Nat)

/-- Additional state observations between boundaries, including before the
first and after the last. The caller owes attribution to the given run and
coverage of every relevant transition, including transient kernel remaps. -/
structure RunHistory where
  run : RealRun
  between : Nat → Nat → List State

def RunHistory.atPoint (h : RunHistory) (tid : Nat) : RunPoint → Option State
  | .start => h.run.start tid
  | .boundary i => (h.run.states tid)[i]?
  | .intermediate n i => (h.between tid n)[i]?

/-- Every thread is covered, including threads without a launch state. -/
def RunHistory.Throughout (h : RunHistory) (P : Nat → RunPoint → State → Prop) : Prop :=
  (∀ tid n, (h.run.states tid).length < n → h.between tid n = []) ∧
  ∀ tid pos s, h.atPoint tid pos = some s → P tid pos s

end OSWitness.Deploy
end
