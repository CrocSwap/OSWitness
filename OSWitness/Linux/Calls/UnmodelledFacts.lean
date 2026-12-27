/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Unmodelled
public import OSWitness.Linux.Calls.IoFacts
/-!
# Unmodelled calls: table checks and non-vacuity (A-F11)

* The table names each call number once, and none of them is a modelled lane B2 call.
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
