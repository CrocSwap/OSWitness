/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Threads
/-!
# C6 for Linux: the instance-level content of `FootprintsDisjoint`, `ParkFrame` and
`SyncGhostFrame` (the laws themselves are stated over the assembled contract, B6).
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem linuxThreads_disjoint (k : LinuxK) (tid tid' : Nat) (va : VA) (ne : tid ≠ tid')
    (h : linuxThreads.footprint k tid va) : ¬ linuxThreads.footprint k tid' va := by
  rintro ⟨h', -⟩
  exact ne (Option.some.inj (h.1.symm.trans h'))

theorem linuxThreads_syncOutside (k : LinuxK) (tid : Nat) (va : VA)
    (h : linuxThreads.syncLocs k va) : ¬ linuxThreads.footprint k tid va :=
  fun hf => hf.2 h

theorem linuxThreads_park (k : LinuxK) (tid : Nat) (w : BitVec 64) :
    (linuxThreads.park k tid w).regions = k.regions ∧ (linuxThreads.park k tid w).stored = k.stored :=
  ⟨rfl, rfl⟩

theorem linuxDeclare_footprint (k : LinuxK) (tid t : Nat) (bs : List Buffer) (va : VA) :
    linuxThreads.footprint (linuxDeclare k tid bs) t va ↔
      linuxThreads.footprint k t va ∧ ¬ InBuffers bs va := by
  simp only [linuxThreads, linuxDeclare, not_or]
  exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem linuxRetire_footprint (k : LinuxK) (tid : Nat) (bs : List Buffer) (va : VA) :
    linuxThreads.footprint (linuxRetire k tid bs) tid va ↔
      linuxThreads.footprint k tid va ∨ InBuffers bs va := by
  simp only [linuxThreads, linuxRetire]
  by_cases hb : InBuffers bs va
  · simp [hb]
  · simp [hb]

theorem linuxRetire_other (k : LinuxK) (tid t : Nat) (bs : List Buffer) (va : VA) (ne : t ≠ tid)
    (sync : ∀ v, InBuffers bs v → k.syncSet v) :
    linuxThreads.footprint (linuxRetire k tid bs) t va ↔ linuxThreads.footprint k t va := by
  simp only [linuxThreads, linuxRetire]
  by_cases hb : InBuffers bs va
  · simp only [hb, ite_true, not_true, and_false, Option.some.injEq]
    exact ⟨fun ⟨h, _⟩ => absurd h.symm ne, fun ⟨_, h⟩ => absurd (sync va hb) h⟩
  · simp [hb]

end OSWitness.Linux
end
