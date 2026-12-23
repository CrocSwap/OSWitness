/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1ProcessFrame

/-! Derive the single-thread projection from the cut and the actual event list.
There is no main-only restriction on the list and no no-spawn assumption.
A terminal outcome has no next live record. This projection counts the run's
own post-states, not an additional post-state for a terminal outcome. -/
@[expose] public section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat} {filters : List (List Nat)}
  {k₀ k l : LinuxK} {st : RunStep} {x : RealRun} {seq : List RunStep} {ks : List LinuxK}

/-- Only the kernel part of the run is needed here. User cycles stutter on K.
The atomic alternatives are the existing deployment relations. -/
def Action (vvar vdso : VA) (fa) (real : Type) [SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat)
    (k l : LinuxK) (st : RunStep) : Prop :=
  let O := linuxOS vvar vdso fa
  (st.kind = .cycle ∧ l = k) ∨ KernelStep O real tidOf k l st ∨
    WakeStep O tidOf k l st ∨ EnvAtomicStep O D tidOf k l st ∨ ReparkStep O tidOf k l st

/-- One record per boundary, including the cut. No quantification over
unobserved intermediate k's in place of the two adjacent records. -/
structure Path (vvar vdso : VA) (fa) (real : Type) [SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat)
    (k₀ : LinuxK) (seq : List RunStep) (ks : List LinuxK) : Prop where
  length : ks.length = seq.length + 1
  first : ks[0]? = some k₀
  step : ∀ (i : Nat) (st : RunStep), seq[i]? = some st →
    ∃ k l, ks[i]? = some k ∧ ks[i + 1]? = some l ∧ Action vvar vdso fa real D tidOf k l st

/-- Slot attribution is needed even with one live tid. Two occupied slots
could otherwise alias it. The observation equation covers every slot. -/
structure Cut (tidOf : Nat → Nat) (main : Nat) (filters : List (List Nat))
    (x : RealRun) (k₀ : LinuxK) (seq : List RunStep) : Prop where
  threads : k₀.threads = [tidOf main]
  installed : k₀.seccompFilters = filters
  mode : k₀.seccompStrict = false
  initial : ∃ s, x.start main = some s
  live : ∀ i s, x.start i = some s → tidOf i ∈ k₀.threads
  unique : ∀ i j s t, x.start i = some s → x.start j = some t → tidOf i = tidOf j → i = j
  starts : StartsAt x.start seq
  observed : ∀ n, (threadStates seq n).map userSide = (x.states n).map userSide

theorem action_frame (pol : Policy fa filters)
    (hf : k.seccompFilters = filters) (hs : k.seccompStrict = false)
    (h : Action vvar vdso fa real D tidOf k l st) :
    Frame k l ∧ ∀ m, ¬ st.spawns m := by
  rcases h with ⟨hc, rfl⟩ | h | h | h | h
  · exact ⟨Frame.refl l, by simp [RunStep.spawns, hc]⟩
  · obtain ⟨_, _, _, _, sp, ha, t, he, ho, _, _, _, spawn⟩ := h
    have f : Frame k l := by
      rcases ho with hr | ⟨hb, _⟩
      · exact event_frame pol hf hs hr
      · exact event_frame pol hf hs hb
    refine ⟨f, ?_⟩
    intro m hm
    unfold RunStep.spawns at hm
    rw [ha] at hm
    cases sp with
    | none => exact hm
    | some n =>
      obtain ⟨hnew, hold⟩ := spawn n rfl
      apply hold
      change tidOf n ∈ k.threads
      rw [← f.1]
      exact hnew
  · obtain ⟨_, _, _, _, ha, _, _, _, _, _, hr, _⟩ := h
    exact ⟨returnAs_frame hr, by simp [RunStep.spawns, ha]⟩
  · rcases h with ⟨_, _, _, _, ha, _, henv, _⟩ | ⟨_, rfl, _, _, _, _, ha, _⟩
    · exact ⟨env_frame henv, by simp [RunStep.spawns, ha]⟩
    · exact ⟨Frame.refl _, by simp [RunStep.spawns, ha]⟩
  · obtain ⟨_, _, _, _, ha, _, _, _, rfl, _⟩ := h
    exact ⟨Frame.refl _, by simp [RunStep.spawns, ha]⟩

theorem Path.frame (path : Path vvar vdso fa real D tidOf k₀ seq ks)
    (pol : Policy fa filters) (hf : k₀.seccompFilters = filters) (hs : k₀.seccompStrict = false)
    {i : Nat} (hit : ks[i]? = some l) : Frame k₀ l := by
  induction i generalizing l with
  | zero =>
    have eq := Option.some.inj (path.first.symm.trans hit)
    rw [← eq]
    exact Frame.refl k₀
  | succ i ih =>
    have hi := (List.getElem?_eq_some_iff.mp hit).choose
    have len := path.length
    have hlt : i < seq.length := by omega
    obtain ⟨k, l', hk, hl, act⟩ := path.step i seq[i] (List.getElem?_eq_getElem hlt)
    have eq := Option.some.inj (hl.symm.trans hit)
    subst l'
    have f := ih hk
    exact f.trans (action_frame pol (f.2.1.trans hf) (f.2.2.trans hs) act).1

theorem Path.noSpawn (path : Path vvar vdso fa real D tidOf k₀ seq ks)
    (pol : Policy fa filters) (hf : k₀.seccompFilters = filters) (hs : k₀.seccompStrict = false)
    {i : Nat} (hit : seq[i]? = some st) : ∀ m, ¬ st.spawns m := by
  obtain ⟨k, l, hk, _, act⟩ := path.step i st hit
  have f := path.frame pol hf hs hk
  exact (action_frame pol (f.2.1.trans hf) (f.2.2.trans hs) act).2

theorem Cut.absent (cut : Cut tidOf main filters x k₀ seq)
    {n : Nat} (ne : n ≠ main) : x.start n = none := by
  cases hn : x.start n with
  | none => rfl
  | some s =>
    obtain ⟨t, ht⟩ := cut.initial
    have hm := cut.live n s hn
    rw [cut.threads, List.mem_singleton] at hm
    exact (ne (cut.unique n main s t hn ht hm)).elim

theorem Cut.onlyMain (cut : Cut tidOf main filters x k₀ seq)
    (path : Path vvar vdso fa real D tidOf k₀ seq ks) (pol : Policy fa filters)
    {i : Nat} (hit : seq[i]? = some st) : st.n = main := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨_, _, _, hi, hs⟩ := cut.starts.2 i st hit (cut.absent ne)
  exact path.noSpawn pol cut.installed cut.mode hi st.n hs

theorem Cut.single (cut : Cut tidOf main filters x k₀ seq)
    (path : Path vvar vdso fa real D tidOf k₀ seq ks) (pol : Policy fa filters) :
    SingleThread main x := by
  intro n ne
  refine ⟨cut.absent ne, (List.map_eq_nil_iff (f := userSide)).mp ?_⟩
  rw [← cut.observed n]
  apply List.map_eq_nil_iff.mpr
  unfold threadStates
  apply List.map_eq_nil_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  simp [cut.onlyMain path pol hi, Ne.symm ne]

end OSWitness.Standard.V1ProcessFrame
end
