/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutReceipts
public import OSWitness.Standard.V1SeqViewIdx

/-! Recover the kernel-indexed SC run from the raw cut receipts. Atomic
access sets use the existing KernelStep convention, including its EC-only
footprint test. Dispatch in Event separately checks the entry kind. These
are model sets and no theorem equates them to all physical accesses. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat} {filters : List (List Nat)}
  {s₀ : State} {k₀ k l : LinuxK} {st : RunStep} {x : RealRun} {h : History}
  {atomicOK : Nat → RunStep → Prop}

theorem Local.cycle {src : Source} (h : Local vvar vdso fa real D tidOf k l st src)
    (hc : st.kind = .cycle) :
    l = k ∧ st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2 := by
  cases src with
  | user => exact h.2
  | entry =>
    obtain ⟨_, _, _, _, _, _, _, ha, _⟩ := h
    rw [hc] at ha
    cases ha
  | wake =>
    obtain ⟨_, _, _, _, _, _, _, _, ha, _⟩ := h
    rw [hc] at ha
    cases ha
  | environment =>
    rcases h with ⟨_, _, _, _, _, _, _, _, _, ha, _⟩ | ⟨_, _, _, _, _, _, ha, _⟩ <;>
      (rw [hc] at ha; cases ha)
  | repark =>
    obtain ⟨_, _, _, _, ha, _⟩ := h
    rw [hc] at ha
    cases ha

/-- The initial memory is the cut's own memory. Retain the original list
and every adjacent kernel pair, even when the list has no own action. -/
theorem Observed.run (obs : Observed real atomicOK s₀ k₀ main x h)
    (laws : Ystep vvar vdso fa real D tidOf h) (pol : Policy fa filters)
    (cut : Cut tidOf main filters x k₀ h.seq) :
    SeqRunK (linuxOS vvar vdso fa) real D tidOf main x k₀ h.seq h.ks := by
  have path := obs.path laws
  refine ⟨obs.length, obs.first, ?_, cut.starts,
    fun _ _ hi => cut.onlyMain path pol hi, ?_, ?_, ?_⟩
  · rw [obs.init]
    refine ⟨?_, obs.sc.2⟩
    intro i a ha
    have sc := obs.sc.1 i a ha
    cases hk : a.kind with
    | cycle => rw [hk] at sc; exact sc
    | atomic r w y sp =>
      rw [hk] at sc
      obtain ⟨k, l, hi, hj, act⟩ := path.step i a ha
      refine ⟨⟨k, l, hi, hj, ?_⟩, sc.2⟩
      rcases act with ⟨hc, _⟩ | hor
      · rw [hk] at hc
        cases hc
      · exact hor
  · intro i a r w y sp ha hk
    cases sp with
    | none => rfl
    | some m =>
      exfalso
      apply path.noSpawn pol cut.installed cut.mode ha m
      simp [RunStep.spawns, hk]
  · intro i a k ha hc hi
    obtain ⟨_, l, hi', hj, _⟩ := path.step i a ha
    have eq := (laws i a k l ha hi hj).cycle hc
    exact hj.trans (congrArg some eq.1)
  · intro i a ha hc
    obtain ⟨k, l, hi, hj, _⟩ := path.step i a ha
    exact ((laws i a k l ha hi hj).cycle hc).2

/-- The boundary facts required by the indexed view construction. -/
structure Boundaries (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tid : O.Tid) (main : Nat) (s : State) (seq : List RunStep) (ks : List O.K) : Prop where
  mainOnly : ∀ (i : Nat) (a : RunStep), seq[i]? = some a → a.n = main
  step : ∀ (i : Nat) (a : RunStep) (k l : O.K), seq[i]? = some a →
    ks[i]? = some k → ks[i + 1]? = some l → StepOK O real D tid k l a
  adjacent : ∀ (i : Nat) (a b : RunStep), seq[i]? = some a → seq[i + 1]? = some b →
    SameRM a.post b.pre
  initial : ∀ a : RunStep, seq[0]? = some a → SameRM s a.pre

theorem Observed.boundaries (obs : Observed real atomicOK s₀ k₀ main x h)
    (laws : Ystep vvar vdso fa real D tidOf h) (pol : Policy fa filters)
    (cut : Cut tidOf main filters x k₀ h.seq) :
    Boundaries (linuxOS vvar vdso fa) real D (tidOf main) main s₀ h.seq h.ks := by
  have only : ∀ (i : Nat) (a : RunStep), h.seq[i]? = some a → a.n = main :=
    fun _ _ ha => cut.onlyMain (obs.path laws) pol ha
  obtain ⟨steps, mem, next, regs⟩ := obs.sc
  refine ⟨only, ?_, ?_, ?_⟩
  · intro i a k l ha hk hl
    rw [← only i a ha]
    have law := laws i a k l ha hk hl
    cases src : h.source i with
    | user =>
      rw [src] at law
      obtain ⟨hc, rfl, hp, hq⟩ := law
      have sc := steps i a ha
      rw [hc] at sc
      exact .inr ⟨sc.1, .inl ⟨sc.2, hp, hq, rfl⟩⟩
    | entry t =>
      rw [src] at law
      obtain ⟨he, ht, ho, _⟩ := law
      rcases ho with hr | ⟨hb, eq⟩
      · exact .inr ⟨he, .inr (.inl ⟨t, ht, hr⟩)⟩
      · exact .inr ⟨he, .inr (.inr (.inl ⟨t, ht, hb, eq⟩))⟩
    | wake r r' =>
      rw [src] at law
      obtain ⟨he, hel, hs, hw, hr, _⟩ := law
      exact .inr ⟨he, .inr (.inr (.inr ⟨hel, r, hs, .inl ⟨r', hw, hr⟩⟩))⟩
    | environment =>
      rw [src] at law
      rcases law with law | law
      · exact .inl ⟨law.1, .inl ⟨law.2.2.2.1, law.2.1, law.2.2.1⟩⟩
      · exact .inl ⟨law.1, .inr ⟨law.2.1, law.2.2.1⟩⟩
    | repark =>
      rw [src] at law
      obtain ⟨he, _, _, _, _, hel, _, ⟨r, hsv⟩, rfl, hpost, _⟩ := law
      exact .inr ⟨he, .inr (.inr (.inr ⟨hel, r, hsv, .inr ⟨hpost, rfl⟩⟩))⟩
  · intro i a b ha hb
    have hr := regs i (i+1) a b ha hb (by omega) (by rw [only i a ha, only _ b hb])
      (fun _ _ h₁ h₂ _ => by omega)
    exact ⟨hr.symm, (next i a b ha hb).symm⟩
  · intro a ha
    have hr := cut.starts.1 0 a s₀ ha (by rw [only 0 a ha]; exact obs.start)
      (fun _ _ hlt _ => by omega)
    exact ⟨hr.symm, (mem a ha).symm⟩


/-- A legacy sequential run (no repark) is a sequential run (Doug D2642 F2 only adds a step). -/
theorem SeqRunKV0.toSeqRunK {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
    {tidOf : Nat → O.Tid} {main : Nat} {x : RealRun} {k0 : O.K} {seq : List RunStep}
    {ks : List O.K} (h : SeqRunKV0 O real D tidOf main x k0 seq ks) :
    SeqRunK O real D tidOf main x k0 seq ks := by
  obtain ⟨len, first, ⟨steps, rest⟩, other⟩ := h
  refine ⟨len, first, ⟨fun i a hit => ?_, rest⟩, other⟩
  have hs := steps i a hit
  cases ha : a.kind <;> rw [ha] at hs
  · exact hs
  · obtain ⟨⟨k, k', hk, hk', hor⟩, fr⟩ := hs
    exact ⟨⟨k, k', hk, hk', hor.elim Or.inl fun h => Or.inr (h.elim Or.inl fun h => Or.inr (Or.inl h))⟩, fr⟩

end OSWitness.Standard.V1ProcessFrame
end
