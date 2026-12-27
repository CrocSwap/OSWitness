/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Munmap
public import OSWitness.Contract.Effects
/-!
# `munmap`: non-vacuity (A-F11). No `K` admits a successful munmap that leaves a page of the range
(other than stack growth pages) in the record.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem munmapRow_clears (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (v : BitVec 64) (h : e.ret = .ok v) (va : VA)
    (hit : (⟨i.args 0, pageRound (i.args 1).toNat⟩ : Buffer).Contains va)
    (notRes : ¬ i.k.stackReserve va) (kept : e.k'.regions va ≠ none) :
    ¬ munmapRow i (.done e u') := by
  intro hm
  obtain ⟨e', u'', hr, -, -, hc⟩ := hm
  cases hr
  rw [h] at hc
  obtain ⟨-, -, -, -, -, -, rg, st, hk, hall⟩ := hc
  apply kept
  rw [hk]
  exact ((hall va).1 (Buffer.containsT_of_contains hit) notRes).1

end OSWitness.Linux
end
