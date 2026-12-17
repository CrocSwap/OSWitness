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

/-! ### Carrying a predicate on each own step's environment chain (D2311 M3)

`OwnStepP P` is `OwnStep` whose environment chain `k, s ⇝ kp, p` also satisfies `P k s kp p`
(CertiFFI's `OwnStepW`, arms verbatim). `seqView_coreW` gives it at every view index `i` with
`P i`, from `P` stated on the run: for each segment of environment steps `[j0, j)` ending at the
own step `j`, from the record and state before the segment to the record before step `j` and its
pre-state. -/

/-- `OwnStep` whose environment chain `k, s ⇝ kp, p` satisfies `P k s kp p`. -/
def OwnStepP (P : O.K → State → O.K → State → Prop) (tid : O.Tid) (k : O.K) (s : State)
    (k' : O.K) (s' : State) : Prop :=
  ∃ kp p, EnvChain O D tid k s kp p ∧ P k s kp p ∧
    ((SailCycleV42 real p s' ∧ p.regs.PSTATE.EL = 0#2 ∧ s'.regs.PSTATE.EL = 0#2 ∧ k' = kp) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.resume s' tid k')) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.block k') ∧ s' = t) ∨
     (p.regs.PSTATE.EL ≠ 0#2 ∧ ∃ r, O.threads.saved kp tid = some r ∧
       ((∃ r', WakeRegs r r' ∧
          O.ReturnAs ⟨r', (userSide p).map, (userSide p).mem⟩ kp tid (.resume s' tid k')) ∨
        (s' = p ∧ k' = kp))))

theorem ownStepP_own {P : O.K → State → O.K → State → Prop} {tid : O.Tid} {k k' : O.K}
    {s s' : State} (h : OwnStepP O real D P tid k s k' s') : OwnStep O real D tid k s k' s' := by
  obtain ⟨kp, p, he, -, h⟩ := h
  exact ⟨kp, p, he, h⟩

theorem ownStepP_mono {P Q : O.K → State → O.K → State → Prop} {tid : O.Tid} {k k' : O.K}
    {s s' : State} (hPQ : ∀ kp p, P k s kp p → Q k s kp p)
    (h : OwnStepP O real D P tid k s k' s') : OwnStepP O real D Q tid k s k' s' := by
  obtain ⟨kp, p, he, hp, h⟩ := h
  exact ⟨kp, p, he, hPQ kp p hp, h⟩

theorem ownStepP_env {R : O.K → State → Prop} {tid : O.Tid} {k k₁ kb : O.K}
    {s q q' b : State} (h₁ : SameRM s q)
    (h₂ : D.envEffects k tid (userSide q) k₁ (userSide q')) (h₃ : q'.regs = q.regs)
    (h₄ : O.threads.saved k₁ tid = O.threads.saved k tid)
    (h : OwnStepP O real D (fun _ _ => R) tid k₁ q' kb b) :
    OwnStepP O real D (fun _ _ => R) tid k s kb b := by
  obtain ⟨kp, p, hc, hr, h⟩ := h
  exact ⟨kp, p, .env h₁ h₂ h₃ h₄ hc, hr, h⟩

/-- Positions `[j0, j)` of `seq` are environment steps. -/
def EnvSeg (seq : List RunStep) (j0 j : Nat) : Prop :=
  j0 ≤ j ∧ ∀ (m : Nat) (st : RunStep), j0 ≤ m → m < j → seq[m]? = some st → st.env = true

theorem envSeg_succ {st : RunStep} {rest : List RunStep} {a j : Nat} (h : EnvSeg rest a j) :
    EnvSeg (st :: rest) (a + 1) (j + 1) := by
  refine ⟨by have := h.1; omega, fun m st' h0 h1 hm => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  exact h.2 m' st' (by omega) (by omega) (by simpa using hm)

theorem envSeg_zero {st : RunStep} {rest : List RunStep} {j : Nat} (he : st.env = true)
    (h : EnvSeg rest 0 j) : EnvSeg (st :: rest) 0 (j + 1) := by
  refine ⟨by omega, fun m st' _ h1 hm => ?_⟩
  cases m with
  | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hm; subst hm; exact he
  | succ m' => exact h.2 m' st' (by omega) (by omega) (by simpa using hm)

theorem ownIdx_cons_succ (main : Nat) (st : RunStep) (rest : List RunStep) (j : Nat) :
    ownIdx main (st :: rest) (j + 1) =
      (if (st.n == main && !st.env) = true then 1 else 0) + ownIdx main rest j := by
  unfold ownIdx
  rw [List.take_succ_cons, List.filter_cons]
  split <;> simp <;> omega

theorem ownIdx_of_envSeg (main : Nat) :
    ∀ (seq : List RunStep) (j : Nat), EnvSeg seq 0 j → ownIdx main seq j = 0
  | [], j, _ => by simp [ownIdx]
  | _ :: _, 0, _ => by simp [ownIdx]
  | st :: rest, j + 1, h => by
    have he : st.env = true := h.2 0 st (by omega) (by omega) rfl
    rw [ownIdx_cons_succ, ownIdx_of_envSeg main rest j
      ⟨by omega, fun m st' _ h1 hm => h.2 (m + 1) st' (by omega) (by omega) (by simpa using hm)⟩]
    simp [he]

/-- The induction of `seqView_coreW`, generalized: the first own step's chain predicate is stated
at a fixed `(kA, sA)` (the record and state before the pending environment steps). -/
theorem seqView_coreW_gen (tid : O.Tid) (main : Nat) (seq : List RunStep) :
    ∀ (P : Nat → O.K → State → O.K → State → Prop) (ks : List O.K) (s : State) (k kA : O.K)
      (sA : State),
    ks.length = seq.length + 1 → ks[0]? = some k →
    (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.n = main) →
    (∀ (i : Nat) (st : RunStep) (ka kb : O.K), seq[i]? = some st → ks[i]? = some ka →
      ks[i + 1]? = some kb → StepOK O real D tid ka kb st) →
    (∀ (i : Nat) (a b : RunStep), seq[i]? = some a → seq[i + 1]? = some b → SameRM a.post b.pre) →
    (∀ st : RunStep, seq[0]? = some st → SameRM s st.pre) →
    (∀ (j : Nat) (st : RunStep) (kb : O.K), EnvSeg seq 0 j → seq[j]? = some st →
      st.env = false → ks[j]? = some kb → P 0 kA sA kb st.pre) →
    (∀ (pr j : Nat) (stp st : RunStep) (ka kb : O.K), EnvSeg seq (pr + 1) j →
      seq[pr]? = some stp → stp.env = false → seq[j]? = some st → st.env = false →
      ks[pr + 1]? = some ka → ks[j]? = some kb → P (ownIdx main seq j) ka stp.post kb st.pre) →
    ∃ ks' : List O.K, ks'.length = (threadStates seq main).length + 1 ∧ ks'[0]? = some k ∧
      (∀ (i : Nat) (b : State), (threadStates seq main)[i]? = some b →
        ViewAt O main seq ks ks' i b) ∧
      (∀ (b : State) (kb : O.K), (threadStates seq main)[0]? = some b → ks'[1]? = some kb →
        OwnStepP O real D (fun _ _ => P 0 kA sA) tid k s kb b) ∧
      (∀ (i : Nat) (a b : State) (ka kb : O.K), (s :: threadStates seq main)[i + 1]? = some a →
        (threadStates seq main)[i + 1]? = some b → ks'[i + 1]? = some ka →
        ks'[i + 2]? = some kb → OwnStepP O real D (P (i + 1)) tid ka a kb b) ∧
      ∃ kl sl kf p, ks'[(threadStates seq main).length]? = some kl ∧
        (s :: threadStates seq main)[(threadStates seq main).length]? = some sl ∧
        EnvChain O D tid kl sl kf p ∧ ks[seq.length]? = some kf := by
  induction seq with
  | nil =>
    intro P ks s k kA sA _ hk _ _ _ _ _ _
    refine ⟨[k], by simp [threadStates], by simp, ?_, ?_, ?_, k, s, k, s, by simp [threadStates],
      by simp [threadStates], .done ⟨rfl, rfl⟩, by simpa using hk⟩
    · intro i b hb
      simp [threadStates] at hb
    · intro b kb hb
      simp [threadStates] at hb
    · intro i a b ka kb _ hb
      simp [threadStates] at hb
  | cons st rest ih =>
    intro P ks s k kA sA hl hk hn hs hc hf hP0 hP
    match ks, hl, hk with
    | k' :: k1 :: ks1, hl, hk =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    have hst := hs 0 st k' k1 rfl rfl rfl
    have hfst := hf st rfl
    have hn0 : st.n = main := hn 0 st rfl
    have hn' : ∀ (i : Nat) (st' : RunStep), rest[i]? = some st' → st'.n = main :=
      fun i st' h => hn (i + 1) st' h
    have hs' : ∀ (i : Nat) (st' : RunStep) (ka kb : O.K), rest[i]? = some st' →
        (k1 :: ks1)[i]? = some ka → (k1 :: ks1)[i + 1]? = some kb → StepOK O real D tid ka kb st' :=
      fun i st' ka kb h ha hb => hs (i + 1) st' ka kb h ha hb
    have hc' : ∀ (i : Nat) (a b : RunStep), rest[i]? = some a → rest[i + 1]? = some b →
        SameRM a.post b.pre := fun i a b ha hb => hc (i + 1) a b ha hb
    have hf' : ∀ b : RunStep, rest[0]? = some b → SameRM st.post b.pre :=
      fun b hb => hc 0 st b rfl hb
    cases henv : st.env with
    | true =>
      obtain ⟨ks'', hl'', hk'', htr, hc0, hcs, kl, sl, kf, pl, hkl, hsl, hcl, hkf⟩ :=
        ih P (k1 :: ks1) st.post k1 kA sA (by simpa using hl) rfl hn' hs' hc' hf'
        (fun j st' kb hseg hj he hkb => hP0 (j + 1) st' kb (envSeg_zero henv hseg)
          (by simpa using hj) he (by simpa using hkb))
        (fun pr j stp st' ka kb hseg hp hpe hj he hka hkb => by
          have := hP (pr + 1) (j + 1) stp st' ka kb (envSeg_succ hseg) (by simpa using hp) hpe
            (by simpa using hj) he (by simpa using hka) (by simpa using hkb)
          rw [ownIdx_cons_succ, hn0, henv] at this
          simp at this ⊢
          exact this)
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
      refine ⟨k' :: r, by simpa using hl'', rfl, ?_, ?_, ?_, ?_⟩
      · intro i b hb
        obtain ⟨j, st', hj, hjn, hje, hjp, hji, hjk⟩ := htr i b hb
        refine ⟨j + 1, st', by simpa using hj, hjn, hje, hjp, ?_, by simpa using hjk⟩
        rw [ownIdx_cons_succ]
        simp [henv, hji]
      · intro b kb hb hkb
        exact ownStepP_env O real D hfst heff.1 heff.2.1 heff.2.2
          (hc0 b kb hb (by simpa using hkb))
      · intro i a b ka kb ha hb hka hkb
        exact hcs i a b ka kb (by simpa using ha) hb (by simpa using hka) (by simpa using hkb)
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
      obtain ⟨ks'', hl'', hk'', htr, hc0, hcs, kl, sl, kf, pl, hkl, hsl, hcl, hkf⟩ :=
        ih (fun i => P (i + 1)) (k1 :: ks1) st.post k1 k1 st.post (by simpa using hl) rfl hn' hs'
        hc' hf'
        (fun j st' kb hseg hj he hkb => by
          have := hP 0 (j + 1) st st' k1 kb (envSeg_succ hseg) rfl henv (by simpa using hj) he rfl
            (by simpa using hkb)
          rw [ownIdx_cons_succ, ownIdx_of_envSeg main rest j hseg] at this
          simp [hn0, henv] at this ⊢
          exact this)
        (fun pr j stp st' ka kb hseg hp hpe hj he hka hkb => by
          have := hP (pr + 1) (j + 1) stp st' ka kb (envSeg_succ hseg) (by simpa using hp) hpe
            (by simpa using hj) he (by simpa using hka) (by simpa using hkb)
          rw [ownIdx_cons_succ] at this
          simp only [hn0, henv, beq_self_eq_true, Bool.not_false, Bool.and_self, if_true] at this
          rwa [Nat.add_comm] at this)
      have hys : threadStates (st :: rest) main = st.post :: threadStates rest main := by
        rw [threadStates_cons, if_pos (c := st.n = main ∧ st.env = false) ⟨hn0, henv⟩]
      rw [hys]
      refine ⟨k' :: ks'', by simp [hl''], rfl, ?_, ?_, ?_,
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
          rw [ownIdx_cons_succ]
          simp [hn0, henv, hji, Nat.add_comm]
      · intro b kb hb hkb
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        subst hb
        rw [List.getElem?_cons_succ, hk''] at hkb
        cases hkb
        refine ⟨k', st.pre, .done hfst,
          hP0 0 st k' ⟨Nat.le_refl 0, fun m _ _ hm _ => absurd hm (Nat.not_lt_zero _)⟩ rfl henv rfl,
          ?_⟩
        rcases hst with ⟨h, -⟩ | ⟨-, h⟩
        · simp [henv] at h
        · rcases h with ⟨hcy, he0, he1, rfl⟩ | h | h | ⟨hel, r, r', hsv, hw, hra⟩
          · exact .inl ⟨hcy, he0, he1, rfl⟩
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr ⟨hel, r, hsv, .inl ⟨r', hw, hra⟩⟩))
      · intro i a b ka kb ha hb hka hkb
        cases i with
        | zero =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha
          subst ha
          rw [List.getElem?_cons_succ, hk''] at hka
          cases hka
          exact ownStepP_mono O real D (fun _ _ h => h)
            (hc0 b kb (by simpa using hb) (by simpa using hkb))
        | succ i =>
          exact hcs i a b ka kb (by simpa using ha) (by simpa using hb) (by simpa using hka)
            (by simpa using hkb)

/-- **`seqView_coreW`** (D2311 M3): `seqView_core` with the index transport (`ViewAt`) and, at every
view index `i`, `OwnStepP (P i)`, from `P` on the run's environment segments (`hP0` for the
first, from the start; `hP` for the later ones, from the previous own step's post-state). -/
theorem seqView_coreW (tid : O.Tid) (main : Nat) (seq : List RunStep)
    (P : Nat → O.K → State → O.K → State → Prop) (ks : List O.K) (s : State) (k : O.K)
    (hl : ks.length = seq.length + 1) (hk : ks[0]? = some k)
    (hn : ∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.n = main)
    (hs : ∀ (i : Nat) (st : RunStep) (ka kb : O.K), seq[i]? = some st → ks[i]? = some ka →
      ks[i + 1]? = some kb → StepOK O real D tid ka kb st)
    (hc : ∀ (i : Nat) (a b : RunStep), seq[i]? = some a → seq[i + 1]? = some b →
      SameRM a.post b.pre)
    (hf : ∀ st : RunStep, seq[0]? = some st → SameRM s st.pre)
    (hP0 : ∀ (j : Nat) (st : RunStep) (kb : O.K), EnvSeg seq 0 j → seq[j]? = some st →
      st.env = false → ks[j]? = some kb → P 0 k s kb st.pre)
    (hP : ∀ (pr j : Nat) (stp st : RunStep) (ka kb : O.K), EnvSeg seq (pr + 1) j →
      seq[pr]? = some stp → stp.env = false → seq[j]? = some st → st.env = false →
      ks[pr + 1]? = some ka → ks[j]? = some kb → P (ownIdx main seq j) ka stp.post kb st.pre) :
    ∃ ks' : List O.K, ks'.length = (threadStates seq main).length + 1 ∧ ks'[0]? = some k ∧
      (∀ (i : Nat) (b : State), (threadStates seq main)[i]? = some b →
        ViewAt O main seq ks ks' i b) ∧
      (∀ (i : Nat) (a b : State) (ka kb : O.K), (s :: threadStates seq main)[i]? = some a →
        (threadStates seq main)[i]? = some b → ks'[i]? = some ka → ks'[i + 1]? = some kb →
        OwnStepP O real D (P i) tid ka a kb b) ∧
      ∃ kl sl kf p, ks'[(threadStates seq main).length]? = some kl ∧
        (s :: threadStates seq main)[(threadStates seq main).length]? = some sl ∧
        EnvChain O D tid kl sl kf p ∧ ks[seq.length]? = some kf := by
  obtain ⟨ks', hl', hk', htr, hc0, hcs, hend⟩ :=
    seqView_coreW_gen O real D tid main seq P ks s k k s hl hk hn hs hc hf hP0 hP
  refine ⟨ks', hl', hk', htr, fun i a b ka kb ha hb hka hkb => ?_, hend⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    rw [hk'] at hka
    cases hka
    exact ownStepP_mono O real D (fun _ _ h => h) (hc0 b kb hb hkb)
  | succ i => exact hcs i a b ka kb ha hb hka hkb

end OSWitness.Standard
end
