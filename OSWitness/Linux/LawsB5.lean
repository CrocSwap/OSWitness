/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.OS
public import OSWitness.Linux.ThreadsFacts
public import OSWitness.Linux.Calls.Table
/-!
# B5's laws for `linuxOS`: threads, futex, sync (sve-byte share of the B5 split)

For sve-v to wire into `linuxOS_laws` (B6). Footprints and sync locations are ghost (`owner`,
`syncSet`, `declaredBy`): footprints are disjoint by construction, and the ghost steps change only
those fields. The futex words are aligned 32-bit words.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

variable (vvar vdso : VA) (calls : CallTable LinuxK Nat) (resumeInv : State → LinuxK → Nat → Prop)

/-- A-F7 (D1548) for `linuxOS`: no invariant needed. -/
theorem linuxOS_footprintsDisjoint : (linuxOS vvar vdso calls resumeInv).FootprintsDisjoint :=
  ⟨fun k _ tid tid' va ne h => linuxThreads_disjoint k tid tid' va ne h,
   fun k _ tid va h => linuxThreads_syncOutside k tid va h⟩

/-- `SameButSync` for a step that changes only the ghost thread fields. -/
theorem linuxOS_sameButSync_of {k k' : LinuxK}
    (h : k' = { k with owner := k'.owner, syncSet := k'.syncSet, declaredBy := k'.declaredBy }) :
    (linuxOS vvar vdso calls resumeInv).SameButSync k k' := by
  rw [h]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, rfl, rfl,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, rfl⟩

/-- A-F7c for `linuxOS`. -/
theorem linuxOS_syncGhostFrame : (linuxOS vvar vdso calls resumeInv).SyncGhostFrame := by
  refine ⟨fun k tid bs hpre => ⟨linuxOS_sameButSync_of vvar vdso calls resumeInv rfl,
      fun va => linuxDeclare_footprint k tid tid bs va, fun va => Iff.rfl,
      fun va => ⟨fun h => by simp [linuxOS, linuxThreads, linuxDeclare, h],
        fun h => by simp [linuxOS, linuxThreads, linuxDeclare, h]⟩,
      fun t va ne => ?_⟩,
    fun k tid bs hs => ⟨linuxOS_sameButSync_of vvar vdso calls resumeInv rfl,
      fun va => linuxRetire_footprint k tid bs va, fun va => Iff.rfl,
      fun va => ⟨fun h => by simp [linuxOS, linuxThreads, linuxRetire, h],
        fun h => by simp [linuxOS, linuxThreads, linuxRetire, h]⟩,
      fun t va ne => linuxRetire_other k tid t bs va ne (fun v hv => (hs v hv).1)⟩⟩
  exact (linuxDeclare_footprint k tid t bs va).trans
    ⟨fun h => h.1, fun h => ⟨h, fun hb => linuxThreads_disjoint k tid t va (Ne.symm ne) (hpre va hb) h⟩⟩

/-- A-F7b/V4 for `linuxOS` with the Linux call table: only futex declares sync words, each an
aligned 32-bit word. -/
theorem linuxOS_syncOfWords (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) :
    (linuxOS vvar vdso (linuxCalls fa) resumeInv).SyncOfWords := by
  intro n args
  have hw : ∀ a b, b ∈ futexSyncWord a → b.len = 4 ∧ b.base.toNat % 4 = 0 := by
    intro a b hb
    unfold futexSyncWord at hb
    split at hb
    · rw [List.mem_singleton] at hb; subst hb; exact ⟨rfl, by assumption⟩
    · cases hb
  refine ⟨fun hn => linuxSyncOf_futex_only (fun h => hn (by rw [h]; exact List.mem_singleton_self _)) args,
    fun b hb => ?_⟩
  show b.len = 4 ∧ b.base.toNat % 4 = 0
  change b ∈ linuxSyncOf n args at hb
  unfold linuxSyncOf at hb
  split at hb
  · rcases List.mem_append.mp hb with h | h
    · exact hw _ _ h
    · split at h
      · exact hw _ _ h
      · cases h
  · cases hb

end OSWitness.Linux
end
