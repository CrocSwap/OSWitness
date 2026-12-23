/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutReceipts
public import OSWitness.Standard.V1LaunchView
import OSWitness.Linux.LaunchWitness

/-! Controls for the single-thread projection only. No claim of a user
instruction, physical execution or a particular program's filter. -/
public section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open OSWitness.Standard.V1LaunchView
open IsaWitness.Std (State)
set_option autoImplicit false

/-- A singleton thread list does not identify a unique start slot by itself. -/
theorem reject_alias {tidOf : Nat → Nat} {x : RealRun} {i j : Nat} {s t : State}
    (ne : i ≠ j) (same : tidOf i = tidOf j) (a : x.start i = some s) (b : x.start j = some t)
    (main filters k seq) : ¬ Cut tidOf main filters x k seq :=
  fun c => ne (c.unique i j s t a b same)

/-- With filter mode and no installed programs, dispatch allows signal
return regardless of the evaluator. Policy must reject that configuration. -/
theorem reject_empty (fa) : ¬ Policy fa [] := by
  obtain ⟨_, k, _, _⟩ := B5Witness.linuxLaunch_init_admits
  intro pol
  have bad := pol { k with seccompFilters := [], seccompStrict := false }
    rfl rfl nrRtSigreturn (by decide) (fun _ => 0) (.inl rfl)
  exact bad.1 rfl

/-- Even a replacement that still rejects thread creation fails exact
filter preservation. -/
theorem reject_replacement {vvar vdso : VA} {fa} {real : Type} [SailReal real]
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat}
    {k l : LinuxK} {st : RunStep} {filters : List (List Nat)}
    (pol : Policy fa filters) (hf : k.seccompFilters = filters)
    (hs : k.seccompStrict = false) (changed : l.seccompFilters ≠ k.seccompFilters) :
    ¬ Action vvar vdso fa real D tidOf k l st :=
  fun h => changed (action_frame pol hf hs h).1.2.1

/-- Per-slot observation fidelity catches a state added to another slot,
even when no start or spawn for it appears in the list. -/
theorem reject_hidden {vvar vdso : VA} {fa} {real : Type} [SailReal real]
    {D : DeploymentConstraints (linuxOS vvar vdso fa)} {tidOf : Nat → Nat}
    {x : RealRun} {main n : Nat} {k : LinuxK} {seq : List RunStep} {ks : List LinuxK}
    {filters : List (List Nat)} (pol : Policy fa filters)
    (path : Path vvar vdso fa real D tidOf k seq ks)
    (ne : n ≠ main) (extra : x.states n ≠ []) : ¬ Cut tidOf main filters x k seq :=
  fun cut => extra (cut.single path pol n ne).2

/-- A nonempty list with one named environment action, two kernel records
and no own post. The deployment condition is v1Deploy_envStep. -/
theorem oneEnvironmentData (vvar vdso : VA) (fa) (real : Type) [SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa))
    (henv : ∀ k tid u l v, EnvStep (linuxOS vvar vdso fa) k tid u l v → D.envEffects k tid u l v)
    (filters : List (List Nat)) (pol : Policy fa filters) :
    ∃ s k x, ∃ h : History, Cut id 0 filters x k h.seq ∧
      Observed real (fun _ a => a.env = true) s k 0 x h ∧
      Ystep vvar vdso fa real D id h ∧ h.seq.length = 1 ∧
      SingleThread 0 x ∧ (∀ i m, ¬ h.birth i m) ∧
      (∀ (i : Nat) (a : RunStep), h.seq[i]? = some a → a.env = true) ∧
      h.ks[h.seq.length]? = some k ∧ (linuxOS vvar vdso fa).Output k = x.output := by
  obtain ⟨s, l, _, _⟩ := B5Witness.linuxLaunch_init_admits
  let O := linuxOS vvar vdso fa
  let k := { l with threads := [0], seccompFilters := filters, seccompStrict := false }
  let x := launchRun O s k 0
  let nonePA : Nat → Prop := fun _ => False
  let st : RunStep := ⟨0, true, .atomic nonePA nonePA nonePA none, s, s⟩
  let h : History := ⟨[st], [k, k], fun _ => .environment, fun _ _ => False⟩
  have he : Local vvar vdso fa real D id k k st .environment := by
    refine .inl ⟨rfl, rfl, rfl, henv _ _ _ _ _ (envStep_hwFlag_refl O k (0 : Nat) (userSide s)),
      .inr (.inl ⟨rfl, rfl, rfl, mapConfined_refl [] _⟩),
      .inr (.inr ⟨0, fun _ hc => (hc rfl).elim⟩),
      nonePA, nonePA, nonePA, rfl, ?_, ?_, fun _ hc => hc⟩
    · intro p
      exact ⟨False.elim, fun hc => hc rfl⟩
    · intro p
      exact ⟨False.elim, fun hc => hc rfl⟩
  have law : Ystep vvar vdso fa real D id h := by
    intro i a m n ha hm hn
    cases i <;> simp [h] at ha
    simp [h] at hm hn
    subst a m n
    exact he
  have obs : Observed real (fun _ a => a.env = true) s k 0 x h := by
    refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro i a ha
        cases i <;> simp [h] at ha
        subst a
        exact ⟨rfl, fun _ _ => rfl⟩
      · intro a ha
        simp [h] at ha
        subst a
        rfl
      · intro i a b _ hb
        simp [h] at hb
      · intro i j a b _ hb ne
        cases j
        · omega
        · simp [h] at hb
    · intro i m
      cases i <;> simp [h, RunStep.spawns, st]
  have cut : Cut id 0 filters x k [st] := by
    refine ⟨rfl, rfl, rfl, ⟨s, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro i t h
      by_cases hi : i = 0
      · simp [k, hi]
      · simp [x, launchRun, hi] at h
    · exact fun _ _ _ _ _ _ eq => eq
    · constructor
      · intro i a t ha ht _
        cases i <;> simp [st] at ha
        subst a
        simp [x, launchRun] at ht
        subst t
        rfl
      · intro i a ha ht
        cases i <;> simp [st] at ha
        subst a
        simp [x, launchRun] at ht
    · intro n
      simp [threadStates, st, x, launchRun]
  exact ⟨s, k, x, h, cut, obs, law, rfl, cut.single (obs.path law) pol,
    obs.noBirth law pol cut.installed cut.mode, by
      intro i a ha
      cases i <;> simp [h] at ha
      subst a
      rfl, rfl, rfl⟩

theorem oneEnvironment (vvar vdso : VA) (fa) (real : Type) [SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa))
    (henv : ∀ k tid u l v, EnvStep (linuxOS vvar vdso fa) k tid u l v → D.envEffects k tid u l v)
    (filters : List (List Nat)) (pol : Policy fa filters) :
    ∃ s k x, ∃ h : History, Cut id 0 filters x k h.seq ∧
      Observed real (fun _ a => a.env = true) s k 0 x h ∧
      Ystep vvar vdso fa real D id h ∧ h.seq.length = 1 ∧
      SingleThread 0 x ∧ ∀ i m, ¬ h.birth i m := by
  obtain ⟨s, k, x, h, cut, obs, law, len, single, births, _⟩ :=
    oneEnvironmentData vvar vdso fa real D henv filters pol
  exact ⟨s, k, x, h, cut, obs, law, len, single, births⟩

end OSWitness.Standard.V1ProcessFrame
end
