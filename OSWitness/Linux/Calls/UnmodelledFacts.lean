/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Unmodelled
public import OSWitness.Linux.Calls.IoFacts
/-!
# Unmodelled calls: table checks and non-vacuity (A-F11)

* The table names each call number once, and none of them is a modelled lane B2 call.
* No call is in `unmodelledCalls` and in `uncoveredCalls`, and the row of the second list allows what the first one
  allows (D4769).
* A non-output unmodelled call never changes the output (`written`).
* An unmodelled call never changes a waiting key (a `K` field outside its change set).
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

set_option maxRecDepth 4096 in
theorem unmodelled_nodup : (unmodelledCalls.map (·.nr)).Nodup := by decide

set_option maxRecDepth 4096 in
theorem unmodelled_not_modelled :
    ∀ c ∈ unmodelledCalls, c.nr ∉ [nrRead, nrWrite, nrOpenat, nrClose, nrFstat, nrNewfstatat] := by
  decide

set_option maxRecDepth 4096 in
theorem uncovered_nodup : (uncoveredCalls.map (·.nr)).Nodup := by decide

set_option maxRecDepth 8192 in
theorem uncovered_not_unmodelled : ∀ c ∈ uncoveredCalls, c.nr ∉ unmodelledCalls.map (·.nr) := by decide

theorem uncoveredRow_of_unmodelled {c : UnmodelledCall} {i : CallInput LinuxK Nat} {r : CallResult LinuxK}
    (h : unmodelledRow c.output i r) : uncoveredRow c i r := .inl h

/-- The record may end at every such call. -/
theorem uncoveredRow_notCovered (c : UnmodelledCall) (i : CallInput LinuxK Nat) :
    uncoveredRow c i (.terminal .notCovered) := .inr (.inr rfl)

/-- A completed call is one that `unmodelledRow` allows, but perhaps for `mlockedAll`. -/
theorem uncoveredRow_done {c : UnmodelledCall} {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    (h : uncoveredRow c i (.done e u')) : ∃ b, ∃ e₀, unmodelledRow c.output i (.done e₀ u') ∧
      e = { e₀ with k' := { e₀.k' with mlockedAll := b } } := by
  rcases h with h | ⟨-, e₀, u₀, h, hd⟩ | hd
  · exact ⟨e.k'.mlockedAll, e, h, rfl⟩
  · cases hd; exact ⟨false, e₀, h, rfl⟩
  · cases hd

theorem unmodelledRow_keeps_output {i : CallInput LinuxK Nat} {e : CallEffect LinuxK}
    {u' : UserSide} (h : unmodelledRow false i (.done e u')) : e.k'.written = i.k.written := by
  rcases h with ⟨e', u'', hd, -, -, fds, written, regions, stored, lazyFree, discards, dumpable, mine, shared, hk, -, hw⟩ |
    ⟨key, hb⟩ | ⟨kind, _, _, hb⟩
  · cases hd
    rw [hk]
    exact hw rfl
  · cases hb
  · cases hb

theorem unmodelledRow_keeps_waiting {o : Bool} {i : CallInput LinuxK Nat}
    {e : CallEffect LinuxK} {u' : UserSide} (h : unmodelledRow o i (.done e u')) :
    e.k'.waiting = i.k.waiting := by
  rcases h with ⟨e', u'', hd, -, -, fds, written, regions, stored, lazyFree, discards, dumpable, mine, shared, hk, -⟩ |
    ⟨key, hb⟩ | ⟨kind, _, _, hb⟩
  · cases hd
    rw [hk]
  · cases hb
  · cases hb

end OSWitness.Linux
end
