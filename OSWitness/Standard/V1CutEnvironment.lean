/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutRun

/-! Raw boundaries count environment actions. View indices count own posts.
This distinction matters even with one thread and an empty view. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {seq : List RunStep} {ks : List O.K} {s₀ : State} {tid : O.Tid} {main : Nat}

/-- Boundary i is the cut at zero, otherwise the preceding raw post. -/
def cutBoundary (s : State) (xs : List RunStep) : Nat → Option State
  | 0 => some s
  | j+1 => xs[j]?.map (·.post)

theorem boundary_after {i : Nat} {a : RunStep} (ha : seq[i]? = some a) :
    cutBoundary s₀ seq (i+1) = some a.post := by simp [cutBoundary, ha]

theorem boundary_last (s : State) (xs : List RunStep) :
    ∃ t, cutBoundary s xs xs.length = some t := by
  generalize he : xs.length = n
  cases n with
  | zero => exact ⟨s, rfl⟩
  | succ i => exact ⟨_, boundary_after (List.getElem?_eq_getElem (l := xs) (i := i) (by omega))⟩

theorem Boundaries.before (b : Boundaries O real D tid main s₀ seq ks)
    {i : Nat} {a : RunStep} {s : State} (hp : cutBoundary s₀ seq i = some s)
    (ha : seq[i]? = some a) : SameRM s a.pre := by
  cases i with
  | zero =>
    have e : s₀ = s := Option.some.inj hp
    exact e ▸ b.initial a ha
  | succ j =>
    obtain ⟨p, hit, rfl⟩ := Option.map_eq_some_iff.mp hp
    exact b.adjacent j p a hit ha

/-- A segment of the very same raw list realizes an EnvChain with exact
endpoints. At zero length the state and record coincide. -/
theorem Boundaries.segment (b : Boundaries O real D tid main s₀ seq ks)
    (hlen : ks.length = seq.length + 1) {i j : Nat} {s t : State} {k l : O.K}
    (seg : EnvSeg seq i j) (hj : j ≤ seq.length)
    (hi : cutBoundary s₀ seq i = some s) (ht : cutBoundary s₀ seq j = some t)
    (hk : ks[i]? = some k) (hl : ks[j]? = some l) :
    EnvChain O D tid k s l t := by
  by_cases eq : i = j
  · subst i
    have es := Option.some.inj (hi.symm.trans ht)
    have ek := Option.some.inj (hk.symm.trans hl)
    subst t l
    exact .done ⟨rfl, rfl⟩
  have lt := Nat.lt_of_le_of_ne seg.1 eq
  have ha := List.getElem?_eq_getElem (l := seq) (i := i) (by omega)
  have hn := List.getElem?_eq_getElem (l := ks) (i := i+1) (by omega)
  have he := seg.2 i _ (Nat.le_refl _) lt ha
  rcases b.step i _ _ _ ha hk hn with ⟨_, eff, regs, saved⟩ | ⟨no, _⟩
  · have tail : EnvSeg seq (i+1) j :=
      ⟨lt, fun m st hm => seg.2 m st (by omega)⟩
    exact .env (b.before hi ha) eff regs saved
      (b.segment hlen tail hj (boundary_after ha) ht hn hl)
  · simp [he] at no
termination_by j - i

theorem own_mono (n : Nat) (xs : List RunStep) {i j : Nat} (le : i ≤ j) :
    ownIdx n xs i ≤ ownIdx n xs j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    apply Nat.le_trans ih
    simp only [ownIdx, List.take_add_one, List.filter_append, List.length_append]
    omega

theorem own_next {i : Nat} {a : RunStep} (ha : seq[i]? = some a)
    (hn : a.n = main) (he : a.env = false) :
    ownIdx main seq (i+1) = ownIdx main seq i + 1 := by
  simp [ownIdx, List.take_add_one, ha, hn, he]

theorem own_end (n : Nat) (xs : List RunStep) :
    ownIdx n xs xs.length = (threadStates xs n).length := by
  simp [ownIdx, threadStates]

/-- An own ordinal picks a unique raw index, even with repeated states. -/
theorem own_unique {i j : Nat} {a c : RunStep} (ha : seq[i]? = some a)
    (hc : seq[j]? = some c) (hn : a.n = main) (hm : c.n = main)
    (he : a.env = false) (hf : c.env = false)
    (eq : ownIdx main seq i = ownIdx main seq j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · have h := own_mono main seq lt
    rw [own_next ha hn he] at h
    omega
  · rfl
  · have h := own_mono main seq gt
    rw [own_next hc hm hf] at h
    omega

theorem Boundaries.trailing (b : Boundaries O real D tid main s₀ seq ks)
    {i : Nat} (hi : i ≤ seq.length)
    (eq : ownIdx main seq i = (threadStates seq main).length) :
    EnvSeg seq i seq.length := by
  refine ⟨hi, ?_⟩
  intro j a le lt ha
  cases he : a.env with
  | true => rfl
  | false =>
    have lo := own_mono main seq le
    have up := own_mono main seq lt
    rw [own_next ha (b.mainOnly j a ha) he, own_end] at up
    omega

end OSWitness.Standard.V1ProcessFrame
end
