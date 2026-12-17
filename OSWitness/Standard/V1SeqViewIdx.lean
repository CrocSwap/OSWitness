/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SeqViewProof
/-!
# Index transport for `seqView_core` (D2311 M2)

`seqView_core` builds the view's kernel records `ks'` from the run's `ks`: `k`, then the record
after each own step. `seqView_coreIdx` is `seqView_core` with that stated (`ViewAt`): view index
`i` is the run's `i`-th own step `j` (`ownIdx`), the view's state there is that step's
post-state, and `ks'[i + 1]` is `ks[j + 1]`. Facts stated on run positions move to view indices
through it.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)

/-- The number of `main`'s own (non-environment) steps before position `j` of `seq`. -/
def ownIdx (main : Nat) (seq : List RunStep) (j : Nat) : Nat :=
  ((seq.take j).filter fun st => st.n == main && !st.env).length

/-- View index `i` (state `b`) is run position `j`: step `j` is `main`'s `i`-th own step, its
post-state is `b`, and the view's record after it is the run's. -/
def ViewAt (main : Nat) (seq : List RunStep) (ks ks' : List O.K) (i : Nat) (b : State) : Prop :=
  ∃ j st, seq[j]? = some st ∧ st.n = main ∧ st.env = false ∧ st.post = b ∧
    ownIdx main seq j = i ∧ ks'[i + 1]? = ks[j + 1]?

/-- `seqView_core` with the index transport (`ViewAt`) of the view it builds. -/
theorem seqView_coreIdx (tid : O.Tid) (main : Nat) (seq : List RunStep) :
    ∀ (ks : List O.K) (s : State) (k : O.K),
    ks.length = seq.length + 1 → ks[0]? = some k →
    (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.n = main) →
    (∀ (i : Nat) (st : RunStep) (ka kb : O.K), seq[i]? = some st → ks[i]? = some ka →
      ks[i + 1]? = some kb → StepOK O real D tid ka kb st) →
    (∀ (i : Nat) (a b : RunStep), seq[i]? = some a → seq[i + 1]? = some b → SameRM a.post b.pre) →
    (∀ st : RunStep, seq[0]? = some st → SameRM s st.pre) →
    ∃ ks' : List O.K, ks'.length = (threadStates seq main).length + 1 ∧ ks'[0]? = some k ∧
      (∀ (i : Nat) (b : State), (threadStates seq main)[i]? = some b →
        ViewAt O main seq ks ks' i b) ∧
      (∀ (i : Nat) (a b : State) (ka kb : O.K), (s :: threadStates seq main)[i]? = some a →
        (threadStates seq main)[i]? = some b → ks'[i]? = some ka → ks'[i + 1]? = some kb →
        OwnStep O real D tid ka a kb b) ∧
      ∃ kl sl kf p, ks'[(threadStates seq main).length]? = some kl ∧
        (s :: threadStates seq main)[(threadStates seq main).length]? = some sl ∧
        EnvChain O D tid kl sl kf p ∧ ks[seq.length]? = some kf := by
  induction seq with
  | nil =>
    intro ks s k _ hk _ _ _ _
    refine ⟨[k], by simp [threadStates], by simp, ?_, ?_, k, s, k, s, by simp [threadStates],
      by simp [threadStates], .done ⟨rfl, rfl⟩, by simpa using hk⟩
    · intro i b hb
      simp [threadStates] at hb
    · intro i a b ka kb _ hb
      simp [threadStates] at hb
  | cons st rest ih =>
    intro ks s k hl hk hn hs hc hf
    match ks, hl, hk with
    | k' :: k1 :: ks1, hl, hk =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    have hst := hs 0 st k' k1 rfl rfl rfl
    have hfst := hf st rfl
    obtain ⟨ks'', hl'', hk'', htr, hown, kl, sl, kf, pl, hkl, hsl, hcl, hkf⟩ :=
      ih (k1 :: ks1) st.post k1 (by simpa using hl) rfl
      (fun i st' h => hn (i + 1) st' h)
      (fun i st' ka kb h ha hb => hs (i + 1) st' ka kb h ha hb)
      (fun i a b ha hb => hc (i + 1) a b ha hb)
      (fun b hb => hc 0 st b rfl hb)
    have hn0 : st.n = main := hn 0 st rfl
    cases henv : st.env with
    | true =>
      have hys : threadStates (st :: rest) main = threadStates rest main := by
        rw [threadStates_cons, if_neg (by simp [henv])]
      rw [hys]
      have heff : D.envEffects k' tid (userSide st.pre) k1 (userSide st.post) ∧
          st.post.regs = st.pre.regs ∧ O.threads.saved k1 tid = O.threads.saved k' tid := by
        rcases hst with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · simp [henv] at h
      obtain ⟨kh, r, rfl⟩ : ∃ kh r, ks'' = kh :: r := by
        cases ks'' with
        | nil => simp at hl''
        | cons kh r => exact ⟨kh, r, rfl⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk''
      subst kh
      refine ⟨k' :: r, by simpa using hl'', rfl, ?_, ?_, ?_⟩
      · intro i b hb
        obtain ⟨j, st', hj, hjn, hje, hjp, hji, hjk⟩ := htr i b hb
        refine ⟨j + 1, st', by simpa using hj, hjn, hje, hjp, ?_, by simpa using hjk⟩
        simpa [ownIdx, List.filter_cons, henv] using hji
      · intro i a b ka kb ha hb hka hkb
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hka
          subst ha hka
          exact ownStep_env O real D hfst heff.1 heff.2.1 heff.2.2
            (hown 0 st.post b k1 kb rfl hb rfl hkb)
        | succ i =>
          exact hown (i + 1) a b ka kb (by simpa using ha) hb hka hkb
      · cases hn' : (threadStates rest main).length with
        | zero =>
          rw [hn'] at hkl hsl
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hkl hsl
          subst hkl hsl
          exact ⟨k', s, kf, pl, by simp, by simp,
            .env hfst heff.1 heff.2.1 heff.2.2 hcl, by simpa using hkf⟩
        | succ m =>
          rw [hn'] at hkl hsl
          exact ⟨kl, sl, kf, pl, by simpa using hkl, by simpa using hsl, hcl, by simpa using hkf⟩
    | false =>
      have hys : threadStates (st :: rest) main = st.post :: threadStates rest main := by
        rw [threadStates_cons, if_pos (c := st.n = main ∧ st.env = false) ⟨hn0, henv⟩]
      rw [hys]
      have hown0 : OwnStep O real D tid k' s k1 st.post := by
        refine ⟨k', st.pre, .done hfst, ?_⟩
        rcases hst with ⟨h, -⟩ | ⟨-, h⟩
        · simp [henv] at h
        · rcases h with ⟨hcy, he0, he1, rfl⟩ | h | h | ⟨hel, r, r', hsv, hw, hra⟩
          · exact .inl ⟨hcy, he0, he1, rfl⟩
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr ⟨hel, r, hsv, .inl ⟨r', hw, hra⟩⟩))
      refine ⟨k' :: ks'', by simp [hl''], rfl, ?_, ?_,
        kl, sl, kf, pl, by simpa using hkl, by simpa using hsl, hcl, by simpa using hkf⟩
      · intro i b hb
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
          refine ⟨0, st, rfl, hn0, henv, hb, by simp [ownIdx], ?_⟩
          simpa using hk''
        | succ i =>
          obtain ⟨j, st', hj, hjn, hje, hjp, hji, hjk⟩ := htr i b (by simpa using hb)
          refine ⟨j + 1, st', by simpa using hj, hjn, hje, hjp, ?_, by simpa using hjk⟩
          simpa [ownIdx, List.filter_cons, henv, hn0] using hji
      · intro i a b ka kb ha hb hka hkb
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb hka
          subst ha hb hka
          rw [List.getElem?_cons_succ, hk''] at hkb
          cases hkb
          exact hown0
        | succ i =>
          exact hown i a b ka kb (by simpa using ha) (by simpa using hb) (by simpa using hka)
            (by simpa using hkb)

end OSWitness.Standard
end
