/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.DeclaredPages

@[expose] public section
namespace OSWitness.Standard
set_option autoImplicit false

/-- Ordered events through finish, inclusive. Page arguments are virtual
page numbers, frame arguments identify physical backing at that event.
The caller supplies complete events, first input and declared ranges.
Persistence concerns writes by the deployment's own memory management.
A change of backing alone is allowed. -/
structure SecretLifetime where
  firstInput : Nat
  finish : Nat
  lockCompleted : Nat → Nat → Prop
  locked : Nat → Nat → Prop
  backing : Nat → Nat → Option Nat
  occupied : Nat → Nat → Prop
  persisted : Nat → Nat → Prop
  coreDump : Nat → Prop

/-- Completion precedes input. Keep the lock and RAM backing through
the final event. Once occupied, protection against persistent writes
continues after the page stops holding a secret. -/
def SecretLifetime.Protected (h : SecretLifetime) (page : Nat) : Prop :=
  (∃ t, t < h.firstInput ∧ h.lockCompleted t page ∧
    ∀ u, t ≤ u → u ≤ h.finish → h.locked u page ∧ ∃ frame, h.backing u page = some frame) ∧
  ∀ t, t ≤ h.finish → h.occupied t page →
    h.firstInput ≤ t ∧
    ∀ u, t ≤ u → u ≤ h.finish → ∀ frame, h.backing u page = some frame → ¬ h.persisted u frame

/-- Only declared ranges are covered. Copies elsewhere, stale freed
frames and privileged host readers require separate treatment. -/
def SecretLifetime.Safe (h : SecretLifetime) (ranges : List DeclaredRange) : Prop :=
  ranges ≠ [] ∧ (∀ r ∈ ranges, r.Valid) ∧ h.firstInput ≤ h.finish ∧
  (∀ t, t ≤ h.finish → ¬ h.coreDump t) ∧
  ∀ page, DeclaredPage ranges page → h.Protected page

end OSWitness.Standard
end
