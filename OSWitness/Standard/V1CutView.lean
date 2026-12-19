/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutEnvironment

/-! Project a suffix from the actual cut, without a launch or first-cycle
requirement. Keep the environment endpoints, including the final one when
the list is empty or ends in an environment action. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {seq : List RunStep} {ks : List O.K} {s₀ : State} {tid : O.Tid} {main : Nat}

/-- The cut or the position immediately after an own step. This rules
out skipping an environment action that happens to stutter. -/
def AtStart (seq : List RunStep) (lo : Nat) : Prop :=
  lo = 0 ∨ ∃ j a, lo = j+1 ∧ seq[j]? = some a ∧ a.env = false

/-- Source segment in the raw list for the pre-action of own step i. -/
def Segment (O : OSContract) (main : Nat) (s₀ : State) (seq : List RunStep)
    (ks : List O.K) (i : Nat) (k : O.K) (s : State) (l : O.K) (p : State) : Prop :=
  ∃ lo j a, AtStart seq lo ∧ EnvSeg seq lo j ∧ cutBoundary s₀ seq lo = some s ∧ ks[lo]? = some k ∧
    seq[j]? = some a ∧ a.env = false ∧ ownIdx main seq j = i ∧
    ks[j]? = some l ∧ a.pre = p

/-- At the last own post (the cut if there is none), identify the raw
boundary, the final record and the intervening environment actions. -/
def Tail (O : OSContract) (D : DeploymentConstraints O) (tid : O.Tid)
    (main : Nat) (s₀ : State) (seq : List RunStep) (ks view : List O.K)
    (kf : O.K) (finish : State) : Prop :=
  let ys := threadStates seq main
  ks[seq.length]? = some kf ∧ cutBoundary s₀ seq seq.length = some finish ∧
  ∃ lo k s, view[ys.length]? = some k ∧ (s₀ :: ys)[ys.length]? = some s ∧
    AtStart seq lo ∧ ks[lo]? = some k ∧ cutBoundary s₀ seq lo = some s ∧ ownIdx main seq lo = ys.length ∧
    EnvSeg seq lo seq.length ∧ EnvChain O D tid k s kf finish

structure IndexedView (O : OSContract) (real : Type) [SailReal real]
    (D : DeploymentConstraints O) (tid : O.Tid) (main : Nat) (s₀ : State) (k₀ : O.K)
    (seq : List RunStep) (ks view : List O.K) (kf : O.K) (finish : State) : Prop where
  length : view.length = (threadStates seq main).length + 1
  first : view[0]? = some k₀
  positions : ∀ (i : Nat) (s : State), (threadStates seq main)[i]? = some s →
    ViewAt O main seq ks view i s
  own : ∀ (i : Nat) (s t : State) (k l : O.K),
    (s₀ :: threadStates seq main)[i]? = some s → (threadStates seq main)[i]? = some t →
    view[i]? = some k → view[i+1]? = some l →
    OwnStepP O real D (Segment O main s₀ seq ks i) tid k s l t
  tail : Tail O D tid main s₀ seq ks view kf finish

variable {view : List O.K} {k₀ k l kf : O.K} {s t finish : State}

/-- The last selected post determines where the pending environment begins. -/
private theorem tail_start
    (pos : ∀ (i : Nat) (s : State), (threadStates seq main)[i]? = some s →
      ViewAt O main seq ks view i s)
    (first : view[0]? = ks[0]?)
    (hk : view[(threadStates seq main).length]? = some k)
    (hs : (s₀ :: threadStates seq main)[(threadStates seq main).length]? = some s) :
    ∃ lo, AtStart seq lo ∧ lo ≤ seq.length ∧ ks[lo]? = some k ∧ cutBoundary s₀ seq lo = some s ∧
      ownIdx main seq lo = (threadStates seq main).length := by
  generalize hn : (threadStates seq main).length = n at hk hs ⊢
  cases n with
  | zero => exact ⟨0, .inl rfl, Nat.zero_le _, first.symm.trans hk, hs, by simp [ownIdx]⟩
  | succ i =>
    obtain ⟨j, a, ha, hm, he, ht, idx, hj⟩ := pos i s hs
    have lt := (List.getElem?_eq_some_iff.mp ha).choose
    refine ⟨j+1, .inr ⟨j, a, rfl, ha, he⟩, lt, hj.symm.trans hk, ?_, ?_⟩
    · rw [← ht]
      exact boundary_after ha
    · rw [own_next ha hm he, idx]

/-- Use the existing indexed construction with a predicate retaining each
actual source interval. Rebuild its final chain to the exact last raw post. -/
theorem Boundaries.toView (b : Boundaries O real D tid main s₀ seq ks)
    (len : ks.length = seq.length + 1) (hk : ks[0]? = some k₀) :
    ∃ v kf finish, IndexedView O real D tid main s₀ k₀ seq ks v kf finish := by
  obtain ⟨v, hv, h0, pos, own, k, s, kf, _, hkl, hsl, _, hf⟩ :=
    seqView_coreW O real D tid main seq (Segment O main s₀ seq ks) ks s₀ k₀ len hk
      b.mainOnly b.step b.adjacent b.initial
      (fun j a l seg ha he hl =>
        ⟨0, j, a, .inl rfl, seg, rfl, hk, ha, he, ownIdx_of_envSeg main seq j seg, hl, rfl⟩)
      (fun i j a c k l seg ha env hc he hi hj =>
        ⟨i+1, j, c, .inr ⟨i, a, rfl, ha, env⟩, seg, boundary_after ha, hi, hc, he, rfl, hj, rfl⟩)
  obtain ⟨lo, start, le, hi, hs, idx⟩ := tail_start (O := O) pos (h0.trans hk.symm) hkl hsl
  obtain ⟨finish, ht⟩ := boundary_last s₀ seq
  have seg := b.trailing le idx
  exact ⟨v, kf, finish, hv, h0, pos, own, hf, ht, lo, k, s, hkl, hsl, start, hi, hs, idx, seg,
    b.segment len seg (Nat.le_refl _) hs ht hi hf⟩

/-- The pre-action selected by OwnStepP and the post selected by ViewAt
belong to one raw action. No determination of a step by user state alone. -/
theorem IndexedView.sameAction
    (v : IndexedView O real D tid main s₀ k₀ seq ks view kf finish)
    (b : Boundaries O real D tid main s₀ seq ks) {i : Nat}
    (hs : (s₀ :: threadStates seq main)[i]? = some s) (ht : (threadStates seq main)[i]? = some t)
    (hk : view[i]? = some k) (hl : view[i+1]? = some l) :
    ∃ lo j a kp, AtStart seq lo ∧ EnvSeg seq lo j ∧ cutBoundary s₀ seq lo = some s ∧ ks[lo]? = some k ∧
      seq[j]? = some a ∧ a.env = false ∧ ownIdx main seq j = i ∧
      ks[j]? = some kp ∧ EnvChain O D tid k s kp a.pre ∧ a.post = t ∧
      ks[j+1]? = some l ∧ StepOK O real D tid kp l a := by
  obtain ⟨kp, p, chain, ⟨lo, j, a, start, seg, ha, h0, hj, he, idx, hp, rfl⟩, _⟩ :=
    v.own i s t k l hs ht hk hl
  obtain ⟨r, c, hr, hm, hc, post, ord, hout⟩ := v.positions i t ht
  have eq := own_unique hj hr (b.mainOnly j a hj) hm he hc (idx.trans ord.symm)
  subst r
  have ac := Option.some.inj (hr.symm.trans hj)
  subst c
  have hf := hout.symm.trans hl
  exact ⟨lo, j, a, kp, start, seg, ha, h0, hj, he, idx, hp, chain, post, hf,
    b.step j a kp l hj hp hf⟩

end OSWitness.Standard.V1ProcessFrame
end
