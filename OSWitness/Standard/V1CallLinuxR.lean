/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CallLinux
public import OSWitness.Linux.OSLaws
public import OSWitness.Deploy.Negatives
/-!
# J4, option B: the restricted Linux contract `linuxOSR` (boss 07:24Z; reviewer-3's shape)

Superseded by option A (Doug D-SPINE-A): the spine's `silentWith` and `resolve`
(Linux/Faults.lean) now carry these clauses, so `linuxOSR` coincides with `linuxOS`, and
`ResidencyRefined` is a theorem (`V1CallLinuxA.residencyRefined`); the D-LINUXOSR row is
withdrawn. This file is kept for its users. History: before option A, the spine left the residency
change's `stored` and `lazyFree` unconstrained, so a hypothesis bounding every model transition was
refuted (reviewer-3's plants), and option B restricted the transitions instead. `linuxOSR` is `linuxOS` with:
- `silent` restricted to `SilentClause`: outside the rseq kernel fields the content is kept or a
  lazy-free byte reads `0`; `rseq_cs` is unchanged or `0`; no lazy-free page is added;
- `resolve` restricted to `ResolveClause`: no lazy-free page is added.
Everything else is `linuxOS`. This is NOT spine: a new Standard instance.

Proved here, with no hypothesis:
- `linuxQuietLawsR`: `QuietLaws linuxOSR tid F (LinuxQuiet tid F)`;
- `linuxOSR_laws`: every contract law holds for `linuxOSR` (the laws that mention `silent` or
  `resolve` are universal over those transitions, so restriction keeps them);
- `linuxOSR_event`: every `linuxOSR` event is a `linuxOS` event (reviewer-3 N2), so universal
  facts at `linuxOS` transfer;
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
memory and the residency, take the rseq update's registers and, when the rseq kernel fields are not
writable, the same forced `SIGSEGV`. -/
theorem gb10FaultsR_silent_total {u : UserSide} {k : LinuxK} {tid : Nat} {u' : UserSide}
    {k' : LinuxK} (h : (gb10Faults linuxRseqOf).silent u k tid u' k') :
    ∃ u'' k'', gb10FaultsR.silent u k tid u'' k'' := by
  obtain ⟨hr, ⟨st, lz, hK⟩, _⟩ := h
  have hupd : RseqUpdate (linuxRseqOf k tid) u ⟨u'.regs, u.map, u.mem⟩ := by
    change RseqUpdate (linuxRseqOf k tid) u u' at hr
    cases hreg : linuxRseqOf k tid with
    | none => rw [hreg] at hr; subst hr; rfl
    | some r =>
      rw [hreg] at hr
      obtain ⟨_, _, _, hc⟩ := hr
      exact ⟨fun _ _ => rfl, rfl, fun _ _ => Or.inl fun _ _ => rfl, hc⟩
  have segv : ∀ (ss : SigState), withSig (space.setResidency k st lz) ss = k' →
      SilentSegv (space.setResidency k st lz) k' tid → u'.regs = u.regs →
      ∃ u'' k'', gb10FaultsR.silent u k tid u'' k'' := by
    intro ss e g hkeep
    obtain ⟨⟨ss', e', h1, h2, h3, h4, h5, h6⟩, h11⟩ := g
    rw [e'] at h11
    have hc : ∀ va, space.content (withSig (space.setResidency k k.stored k.lazyFree) ss')
        ⟨u'.regs, u.map, u.mem⟩ va = space.content k u va := fun _ => rfl
    have hs : SilentSegv (space.setResidency k k.stored k.lazyFree)
        (withSig (space.setResidency k k.stored k.lazyFree) ss') tid :=
      ⟨⟨ss', rfl, h1, h2, h3, h4, h5, h6⟩, h11⟩
    exact ⟨⟨u'.regs, u.map, u.mem⟩, withSig (space.setResidency k k.stored k.lazyFree) ss',
      ⟨hupd, ⟨_, _, fun _ => .inr ⟨hs, hkeep⟩, fun _ => ⟨hs, hkeep⟩⟩,
        fun va _ => Or.inl (hc va), fun _ _ => Or.inl (by rw [funext hc]), fun _ h => h⟩,
      ⟨fun va _ => .inl (hc va), fun _ _ => .inl (by rw [funext hc]), fun _ h => h⟩⟩
  by_cases hw : RseqWritable (linuxRseqOf k tid) k
  · rcases hK.1 hw with ⟨-, hrd⟩ | ⟨g, hkeep⟩
    · have hc : ∀ va, space.content (space.setResidency k k.stored k.lazyFree)
          ⟨u'.regs, u.map, u.mem⟩ va = space.content k u va := fun _ => rfl
      exact ⟨⟨u'.regs, u.map, u.mem⟩, space.setResidency k k.stored k.lazyFree,
        ⟨hupd, ⟨_, _, silentK_of_writable _ hw hrd⟩, fun va _ => Or.inl (hc va),
          fun _ _ => Or.inl (by rw [funext hc]), fun _ h => h⟩,
        ⟨fun va _ => .inl (hc va), fun _ _ => .inl (by rw [funext hc]), fun _ h => h⟩⟩
    · exact segv g.1.choose g.1.choose_spec.1.symm g hkeep
  · obtain ⟨g, hkeep⟩ := hK.2 hw
    exact segv g.1.choose g.1.choose_spec.1.symm g hkeep

/-- Wherever the spine's resolve has a transition, the restricted one has one: the same stored
bytes and stack reserve, the lazy-free set kept. -/
theorem gb10FaultsR_resolve_total {ent : Entry} {k : LinuxK} {tid : Nat} {k' : LinuxK}
    (h : (gb10Faults linuxRseqOf).resolve ent k tid k') :
    ∃ k'', gb10FaultsR.resolve ent k tid k'' := by
  obtain ⟨st, _, sr, hsr, _⟩ := h
  exact ⟨{ space.setResidency k st k.lazyFree with stackReserve := sr },
    ⟨st, k.lazyFree, sr, hsr, fun _ h => h, rfl⟩, fun _ h => h⟩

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

/-! ## Refinement (reviewer-3 N2): every `linuxOSR` event is a `linuxOS` event

So universal facts stated at `linuxOS` (the v1 chain) hold at `linuxOSR`; existential/progress facts
go the other way through `gb10FaultsR_silent_total` and `gb10FaultsR_resolve_total`. -/

/-- A call's outcome does not read the fault family (case by case: `CallOutcome` is defined by
pattern matching, so the two do not unfold to each other at once). -/
theorem linuxOSR_callOutcome (u : UserSide) (k : LinuxK) (tid : Nat) (res : CallResult LinuxK)
    (o : EventOutcome LinuxK Nat) :
    (linuxOSR vvar vdso fa).CallOutcome u k tid res o ↔
      (linuxOS vvar vdso fa).CallOutcome u k tid res o := by
  cases res <;> exact Iff.rfl

/-- The SVC event does not read the fault family. -/
theorem linuxOSR_svcEvent {u : UserSide} {k : LinuxK} {tid : Nat} {o : EventOutcome LinuxK Nat}
    (h : (linuxOSR vvar vdso fa).SvcEvent u k tid o) :
    (linuxOS vvar vdso fa).SvcEvent u k tid o := by
  unfold OSContract.SvcEvent at h ⊢
  have hc : (linuxOSR vvar vdso fa).calls = (linuxOS vvar vdso fa).calls := rfl
  rw [hc] at h
  have hco := linuxOSR_callOutcome vvar vdso fa
  split <;> rename_i heq <;> rw [heq] at h <;> dsimp only at h
  all_goals first
    | exact h
    | (obtain ⟨u', h⟩ := h; exact ⟨u', (hco _ _ _ _ _).1 h⟩)
    | (by_cases hn : callNr u = (linuxOS vvar vdso fa).calls.nrSigreturn
       · rw [if_pos hn] at h ⊢; exact h
       · rw [if_neg hn] at h ⊢
         split <;> rename_i heq2 <;> rw [heq2] at h <;> dsimp only at h
         · obtain ⟨res, hr, h⟩ := h; exact ⟨res, hr, (hco _ _ _ _ _).1 h⟩
         · obtain ⟨u', h⟩ := h; exact ⟨u', (hco _ _ _ _ _).1 h⟩)

theorem linuxOSR_faultEvent {ent : Entry} {u : UserSide} {k : LinuxK} {tid : Nat}
    {o : EventOutcome LinuxK Nat} (h : (linuxOSR vvar vdso fa).FaultEvent ent u k tid o) :
    (linuxOS vvar vdso fa).FaultEvent ent u k tid o := by
  obtain ⟨cls, hc, h⟩ := h
  refine ⟨cls, hc, ?_⟩
  cases cls with
  | resolved =>
    obtain ⟨k', u', hr, h1, h2, h3, h4⟩ := h
    exact ⟨k', u', hr.1, h1, h2, h3, h4⟩
  | emulated => exact h
  | unresolved sig => exact h
  | silent =>
    obtain ⟨u', k', hs, h⟩ := h
    exact ⟨u', k', hs.1, h⟩

theorem linuxOSR_asyncEvent {ent : Entry} {u : UserSide} {k : LinuxK} {tid : Nat}
    {o : EventOutcome LinuxK Nat} (h : (linuxOSR vvar vdso fa).AsyncEvent ent u k tid o) :
    (linuxOS vvar vdso fa).AsyncEvent ent u k tid o := by
  obtain ⟨cls, hc, h⟩ := h
  refine ⟨cls, hc, ?_⟩
  cases cls with
  | silent =>
    obtain ⟨u', k', hs, h⟩ := h
    exact ⟨u', k', hs.1, h⟩
  | unresolved sig => exact h
  | resolved => exact h.elim
  | emulated => exact h.elim

/-- **Refinement.** Every kernel event of `linuxOSR` is one of `linuxOS`. -/
theorem linuxOSR_event {s t : State} {k : LinuxK} {tid : Nat} {o : EventOutcome LinuxK Nat}
    (h : (linuxOSR vvar vdso fa).Event s t k tid o) : (linuxOS vvar vdso fa).Event s t k tid o := by
  rcases h with h | h
  · exact .inl h
  · refine .inr ?_
    split at h
    · rw [if_pos ‹_›]
      split at h
      · rw [if_pos ‹_›]
        exact linuxOSR_svcEvent vvar vdso fa h
      · rw [if_neg ‹_›]; exact linuxOSR_faultEvent vvar vdso fa h
    · rw [if_neg ‹_›]; exact linuxOSR_asyncEvent vvar vdso fa h

/-! ## R-B1: the deployment premise for option B, in the Trust shape (Doug item)

"Real Linux runs are `linuxOSR` runs" enters Lean only as the EXISTING trusted premise `Trust`
instantiated at `linuxOSR` (burn-3 R-B1, reviewer-3): every execution of a deployment over
`linuxOSR` has a sequential AArch64 view whose kernel steps are `linuxOSR` steps. It is never a ∀
over model edges (that shape is refutable: `rev3_not_residencyRefined`). It is a premise only when
a claim takes it as a hypothesis, which waits for Doug (boss 07:34Z); phasec row `D-LINUXOSR`. -/

/-- **R-B1.** `Trust` at the restricted contract. -/
abbrev TrustOSR (real : Type) [SailReal real] (D : OSWitness.Deploy.DeploymentConstraints
    (linuxOSR vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat) : Prop :=
  OSWitness.Deploy.Trust (linuxOSR vvar vdso fa) real D tidOf main

/-- Non-vacuity of `TrustOSR`'s conclusion (`seqAArch64_one_cycle` at `linuxOSR`): a one-cycle run
from a launch state, with no kernel event and so no silent edge, satisfies `SeqAArch64`. -/
theorem seqAArch64OSR_one_cycle {real : Type} [SailReal real]
    {D : OSWitness.Deploy.DeploymentConstraints (linuxOSR vvar vdso fa)} {tidOf : Nat → Nat}
    {main : Nat} {x : RealRun} {s s' : State} {k0 : LinuxK}
    (hstart : x.start main = some s) (hinit : (linuxOSR vvar vdso fa).launch.init s k0 (tidOf main))
    (hground : OSWitness.Deploy.LaunchGroundAt (linuxOSR vvar vdso fa) D s k0 (tidOf main))
    (hmem : s.mem = x.init) (hcyc : SailCycleV42 real s s')
    (hel : s.regs.PSTATE.EL = 0#2 ∧ s'.regs.PSTATE.EL = 0#2)
    (hstates : (x.states main).map userSide = [userSide s'])
    (hout : (linuxOSR vvar vdso fa).Output k0 = x.output) :
    OSWitness.Deploy.SeqAArch64 (linuxOSR vvar vdso fa) real D tidOf main x :=
  OSWitness.Deploy.seqAArch64_one_cycle hstart hinit hground hmem hcyc hel hstates hout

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
        refine ⟨?_, hq.single, hq.rseq, hq.low, hq.lazy⟩
        intro n h1 h2
        simp only [withSig] at ha hb h1 h2 ⊢
        rw [ha] at h1 h2; rw [hb]
        exact hq.handled n h1 h2
  silent := by
    intro k u u' k' hq h
    obtain ⟨⟨hr, ⟨st, lz, hK⟩, _⟩, hS⟩ := h
    have hH := handledBlocked_silent (k1 := space.setResidency k st lz) rfl hq.handled hK
    rcases silentK_sig hK with rfl | ⟨s, rfl⟩
    all_goals
      refine ⟨⟨?_, fun _ => rfl, fun va hF => ?_⟩,
        hH, hq.single, fun a ha => ⟨?_, (hq.rseq a ha).2⟩, hq.low,
        fun va hF hl => hq.lazy va hF (hS.2.2 va hl)⟩
      · change RseqUpdate (linuxRseqOf k tid) u u' at hr
        unfold linuxRseqOf at hr
        cases hreg : k.rseqReg tid with
        | none => rw [hreg] at hr; exact congrArg UserSide.regs hr
        | some a =>
          rw [hreg] at hr
          obtain ⟨_, _, _, hc⟩ := hr
          rw [critical_none_of_content (hq.rseq a hreg).1] at hc
          exact hc
      · rcases hS.1 va (fun a ha h => (hq.rseq a ha).2 va hF (inBuffersT_of_inBuffers h)) with
          e | ⟨hl, _⟩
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
  save := fun k u hq => ⟨hq.handled, hq.single, hq.rseq, hq.low, hq.lazy⟩
  resolve := by
    intro ent k u k' u' hq hr _ _ hc
    obtain ⟨⟨st, lz, sr, _, _, rfl⟩, hlz⟩ := hr
    refine ⟨hq.handled, hq.single, fun a ha => ⟨?_, (hq.rseq a ha).2⟩, hq.low,
      fun va hF hl => hq.lazy va hF (hlz va hl)⟩
    have : space.content _ u' = space.content k u := funext hc
    rw [this]; exact (hq.rseq a ha).1

end OSWitness.Standard
end
