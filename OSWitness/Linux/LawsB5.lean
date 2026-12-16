/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.OS
public import OSWitness.Linux.ThreadsFacts
public import OSWitness.Linux.Calls.Table
public import OSWitness.Linux.Calls.TableLawsLift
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

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-- A-F7 (D1548) for `linuxOS`: no invariant needed. -/
theorem linuxOS_footprintsDisjoint : (linuxOS vvar vdso fa).FootprintsDisjoint :=
  ⟨fun k _ tid tid' va ne h => linuxThreads_disjoint k tid tid' va ne h,
   fun k _ tid va h => linuxThreads_syncOutside k tid va h⟩

/-- `SameButSync` for a step that changes only the ghost thread fields. -/
theorem linuxOS_sameButSync_of {k k' : LinuxK}
    (h : k' = { k with owner := k'.owner, syncSet := k'.syncSet, declaredBy := k'.declaredBy }) :
    (linuxOS vvar vdso fa).SameButSync k k' := by
  rw [h]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, rfl, rfl,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, rfl⟩

/-- A-F7c for `linuxOS`. -/
theorem linuxOS_syncGhostFrame : (linuxOS vvar vdso fa).SyncGhostFrame := by
  refine ⟨fun k tid bs hpre => ⟨linuxOS_sameButSync_of vvar vdso fa rfl,
      fun va => linuxDeclare_footprint k tid tid bs va, fun va => Iff.rfl,
      fun va => ⟨fun h => by simp [linuxOS, linuxThreads, linuxDeclare, h],
        fun h => by simp [linuxOS, linuxThreads, linuxDeclare, h]⟩,
      fun t va ne => ?_⟩,
    fun k tid bs hs => ⟨linuxOS_sameButSync_of vvar vdso fa rfl,
      fun va => linuxRetire_footprint k tid bs va, fun va => Iff.rfl,
      fun va => ⟨fun h => by simp [linuxOS, linuxThreads, linuxRetire, h],
        fun h => by simp [linuxOS, linuxThreads, linuxRetire, h]⟩,
      fun t va ne => linuxRetire_other k tid t bs va ne (fun v hv => (hs v hv).1)⟩⟩
  exact (linuxDeclare_footprint k tid t bs va).trans
    ⟨fun h => h.1, fun h => ⟨h, fun hb => linuxThreads_disjoint k tid t va (Ne.symm ne) (hpre va hb) h⟩⟩

/-- A-F7b/V4 for `linuxOS` with the Linux call table: only futex declares sync words, each an
aligned 32-bit word. -/
theorem linuxOS_syncOfWords : (linuxOS vvar vdso fa).SyncOfWords := by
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

/-- A-F7 grounding for `linuxOS`, given that every row keeps the footprint registry
(`owner`, `syncSet`). -/
theorem linuxOS_footprintsByCalls_of (h : ∀ n row, (linuxCalls fa).row n = some row → ∀ i e u', row i (.done e u') →
      e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet) :
    (linuxOS vvar vdso fa).FootprintsByCalls := by
  intro n row hrow i e u' hr
  obtain ⟨ho, hs⟩ := h n row hrow i e u' hr
  refine ⟨fun _ tid va => ?_, fun va => ?_⟩
  · show (e.k'.owner va = some tid ∧ ¬ e.k'.syncSet va) ↔ (i.k.owner va = some tid ∧ ¬ i.k.syncSet va)
    rw [ho, hs]
  · show e.k'.syncSet va ↔ i.k.syncSet va
    rw [hs]

/-- A-F7 determinacy for `linuxOS`: both results keep the registry of `i.k`. -/
theorem linuxOS_footprintCallsDetermined_of (h : ∀ n row, (linuxCalls fa).row n = some row → ∀ i e u', row i (.done e u') →
      e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet) :
    (linuxOS vvar vdso fa).FootprintCallsDetermined := by
  intro n row hrow _ i e₁ e₂ u₁ u₂ h₁ h₂ _
  obtain ⟨ho₁, hs₁⟩ := h n row hrow i e₁ u₁ h₁
  obtain ⟨ho₂, hs₂⟩ := h n row hrow i e₂ u₂ h₂
  refine ⟨fun tid va => ?_, fun va => ?_⟩
  · show (e₁.k'.owner va = some tid ∧ ¬ e₁.k'.syncSet va) ↔
      (e₂.k'.owner va = some tid ∧ ¬ e₂.k'.syncSet va)
    rw [ho₁, hs₁, ho₂, hs₂]
  · show e₁.k'.syncSet va ↔ e₂.k'.syncSet va
    rw [hs₁, hs₂]

/-- A-F7 grounding for `linuxOS`: no row changes the footprint registry. -/
theorem linuxOS_footprintsByCalls : (linuxOS vvar vdso fa).FootprintsByCalls :=
  linuxOS_footprintsByCalls_of vvar vdso fa TableLaws.linuxCalls_ownerKept

/-- A-F7 determinacy for `linuxOS`. -/
theorem linuxOS_footprintCallsDetermined : (linuxOS vvar vdso fa).FootprintCallsDetermined :=
  linuxOS_footprintCallsDetermined_of vvar vdso fa TableLaws.linuxCalls_ownerKept

end OSWitness.Linux
end
