/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CallLinux
public import OSWitness.Linux.OSLaws
/-!
# J4, option B: the restricted Linux contract `linuxOSR` (boss 07:24Z; reviewer-3's shape)

The spine's `silentWith` and `resolve` (Linux/Faults.lean) leave the residency change's `stored`
and `lazyFree` unconstrained, so any hypothesis bounding every model transition, such as
`ResidencyRefined`, is refuted by the current model (reviewer-3's plants). Option B restricts the
transitions instead. `linuxOSR` is `linuxOS` with:
- `silent` restricted to `SilentClause`: outside the rseq kernel fields the content is kept or a
  lazy-free byte reads `0`; `rseq_cs` is unchanged or `0`; no lazy-free page is added;
- `resolve` restricted to `ResolveClause`: no lazy-free page is added.
Everything else is `linuxOS`. This is NOT spine: a new Standard instance.

Proved here, with no hypothesis:
- `linuxQuietLawsR`: `QuietLaws linuxOSR tid F (LinuxQuiet tid F)`;
- `linuxOSR_laws`: every contract law holds for `linuxOSR` (the laws that mention `silent` or
  `resolve` are universal over those transitions, so restriction keeps them);
- non-vacuity (reviewer-3 condition 1): from every state where the spine's `silent` (`resolve`)
  has a transition, the restricted one has one too (`gb10FaultsR_silent_total`,
  `gb10FaultsR_resolve_total`). So `QuietLaws` does not hold because silent events never fire.

The gap "real Linux runs are `linuxOSR` runs" is a deployment row (runtime-arch, D1772.3: reclaim
and migration keep bytes; the kernel writes only `0` to `rseq_cs`; no `MADV_FREE` after the seal).
If Doug re-freezes Linux/Faults.lean with these clauses, `linuxOSR` and `linuxOS` coincide and the
row goes away.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The refined silent clause for thread `tid` (the content and `rseq_cs` part of
`ResidencyRefined`, plus no new lazy-free page). -/
def SilentClause (u : UserSide) (k : LinuxK) (tid : Nat) (u' : UserSide) (k' : LinuxK) : Prop :=
  (∀ va, (∀ a, k.rseqReg tid = some a → ¬ InBuffers (linuxRseq a.1).kernelFields va) →
    space.content k' u' va = space.content k u va ∨
      (k.lazyFree va ∧ space.content k' u' va = some 0#8)) ∧
  (∀ a, k.rseqReg tid = some a →
    readLE (space.content k' u') (a.1 + 8#64) 8 = readLE (space.content k u) (a.1 + 8#64) 8 ∨
      readLE (space.content k' u') (a.1 + 8#64) 8 = some 0) ∧
  ∀ va, k'.lazyFree va → k.lazyFree va

/-- The refined resolve clause: no new lazy-free page. -/
def ResolveClause (k k' : LinuxK) : Prop := ∀ va, k'.lazyFree va → k.lazyFree va

/-- GB10's fault family with `silent` and `resolve` restricted. -/
def gb10FaultsR : FaultSpec LinuxK Nat :=
  { gb10Faults linuxRseqOf with
    silent := fun u k tid u' k' =>
      (gb10Faults linuxRseqOf).silent u k tid u' k' ∧ SilentClause u k tid u' k'
    resolve := fun ent k tid k' =>
      (gb10Faults linuxRseqOf).resolve ent k tid k' ∧ ResolveClause k k' }

/-- The restricted Linux contract (option B). -/
def linuxOSR (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) : OSContract :=
  { linuxOS vvar vdso fa with faults := gb10FaultsR }

/-! ## Non-vacuity (reviewer-3 condition 1) -/

/-- Wherever the spine's silent event has a transition, the restricted one has one: keep the
memory and the residency, take the rseq update's registers. -/
theorem gb10FaultsR_silent_total {u : UserSide} {k : LinuxK} {tid : Nat} {u' : UserSide}
    {k' : LinuxK} (h : (gb10Faults linuxRseqOf).silent u k tid u' k') :
    ∃ u'' k'', gb10FaultsR.silent u k tid u'' k'' := by
  obtain ⟨hr, _⟩ := h
  refine ⟨⟨u'.regs, u.map, u.mem⟩, space.setResidency k k.stored k.lazyFree, ⟨?_, _, _, rfl⟩, ?_⟩
  · change RseqUpdate (linuxRseqOf k tid) u u' at hr
    change RseqUpdate (linuxRseqOf k tid) u ⟨u'.regs, u.map, u.mem⟩
    cases hreg : linuxRseqOf k tid with
    | none => rw [hreg] at hr; subst hr; rfl
    | some r =>
      rw [hreg] at hr
      obtain ⟨_, _, hc⟩ := hr
      exact ⟨fun _ _ => rfl, rfl, hc⟩
  · have hc : ∀ va, space.content (space.setResidency k k.stored k.lazyFree)
        ⟨u'.regs, u.map, u.mem⟩ va = space.content k u va := fun _ => rfl
    exact ⟨fun va _ => .inl (hc va), fun _ _ => .inl (by rw [funext hc]), fun _ h => h⟩

/-- Wherever the spine's resolve has a transition, the restricted one has one: the same stored
bytes and stack reserve, the lazy-free set kept. -/
theorem gb10FaultsR_resolve_total {ent : Entry} {k : LinuxK} {tid : Nat} {k' : LinuxK}
    (h : (gb10Faults linuxRseqOf).resolve ent k tid k') :
    ∃ k'', gb10FaultsR.resolve ent k tid k'' := by
  obtain ⟨st, _, sr, hsr, _⟩ := h
  exact ⟨{ space.setResidency k st k.lazyFree with stackReserve := sr },
    ⟨st, k.lazyFree, sr, hsr, rfl⟩, fun _ h => h⟩

/-! ## The laws (reviewer-3 condition 2) -/

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

theorem linuxOSR_laws : (linuxOSR vvar vdso fa).Laws := by
  have L := linuxOS_laws vvar vdso fa
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := L.stepsKeepFootprints
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := L.stepsKeepOutput
  exact
  { callsFramed := L.callsFramed
    regionsFramed := L.regionsFramed
    faultsByRegion := L.faultsByRegion
    silentRseq := fun u k tid u' k' h => L.silentRseq u k tid u' k' h.1
    resumeKeys := L.resumeKeys
    resumeShape := L.resumeShape
    launchShape := L.launchShape
    resumesNamed := OSContract.resumesNamed_holds _
    footprintsDisjoint := L.footprintsDisjoint
    parkFrame := L.parkFrame
    launchOutputEmpty := L.launchOutputEmpty
    rowsKeepOutput := L.rowsKeepOutput
    stepsKeepOutput := ⟨o1, o2, o3, fun u k tid u' k' h => o4 u k tid u' k' h.1,
      fun ent k tid k' h => o5 ent k tid k' h.1, o6, o7⟩
    residencyFrame := L.residencyFrame
    kernelRegionsVvar := L.kernelRegionsVvar
    footprintsByCalls := L.footprintsByCalls
    rowWritesDeclared := L.rowWritesDeclared
    rowReadsDeclared := L.rowReadsDeclared
    syncOfWords := L.syncOfWords
    syncGhostFrame := L.syncGhostFrame
    stepsKeepFootprints := ⟨f1, f2, f3, fun u k tid u' k' h => f4 u k tid u' k' h.1,
      fun ent k tid k' h => f5 ent k tid k' h.1, f6, f7⟩
    footprintCallsDetermined := L.footprintCallsDetermined
    invLaunch := L.invLaunch
    invEvent := fun _ _ _ _ _ _ _ _ _ => ⟨⟩
    invGhost := L.invGhost
    invResidency := L.invResidency }

/-! ## J4 for `linuxOSR`, with no hypothesis -/

/-- **J4 (option B).** `LinuxQuiet` meets `QuietLaws` for the restricted contract, with no
hypothesis. -/
theorem linuxQuietLawsR (tid : Nat) (F : VA → Prop) :
    QuietLaws (linuxOSR vvar vdso fa) tid F (LinuxQuiet tid F) where
  deliver := by
    intro k u sig forced o hq hf h
    rcases linux_deliver (vvar := vvar) (vdso := vdso) (fa := fa) hq.handled hf h with
      h | ⟨t, k', ho, hu, ⟨s', rfl⟩, ha, hb⟩
    · exact .inl h
    · refine .inr ⟨t, withSig k s', ho, ?_, ?_⟩
      · rw [hu]; exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
      · rw [hu]
        refine ⟨?_, hq.single, hq.rseq, hq.lazy⟩
        intro n h1 h2
        simp only [withSig] at ha hb h1 h2 ⊢
        rw [ha] at h1 h2; rw [hb]
        exact hq.handled n h1 h2
  silent := by
    intro k u u' k' hq h
    obtain ⟨⟨hr, st, lz, rfl⟩, hS⟩ := h
    refine ⟨⟨?_, fun _ => rfl, fun va hF => ?_⟩,
      hq.handled, hq.single, fun a ha => ⟨?_, (hq.rseq a ha).2⟩,
      fun va hF hl => hq.lazy va hF (hS.2.2 va hl)⟩
    · change RseqUpdate (linuxRseqOf k tid) u u' at hr
      unfold linuxRseqOf at hr
      cases hreg : k.rseqReg tid with
      | none => rw [hreg] at hr; exact congrArg UserSide.regs hr
      | some a =>
        rw [hreg] at hr
        obtain ⟨_, _, hc⟩ := hr
        rw [critical_none_of_content (hq.rseq a hreg).1] at hc
        exact hc
    · rcases hS.1 va (fun a ha => (hq.rseq a ha).2 va hF) with e | ⟨hl, _⟩
      · exact e
      · exact absurd hl (hq.lazy va hF)
    · rcases hS.2.1 a ha with e | e
      · exact e.trans (hq.rseq a ha).1
      · exact e
  noPeer := by
    intro k u regs tid' hq hm
    change tid' ∈ k.threads at hm
    rw [hq.single] at hm
    exact List.mem_singleton.mp hm
  save := fun k u hq => ⟨hq.handled, hq.single, hq.rseq, hq.lazy⟩
  resolve := by
    intro ent k u k' u' hq hr _ _ hc
    obtain ⟨⟨st, lz, sr, _, rfl⟩, hlz⟩ := hr
    refine ⟨hq.handled, hq.single, fun a ha => ⟨?_, (hq.rseq a ha).2⟩,
      fun va hF hl => hq.lazy va hF (hlz va hl)⟩
    have : space.content _ u' = space.content k u := funext hc
    rw [this]; exact (hq.rseq a ha).1

end OSWitness.Standard
end
