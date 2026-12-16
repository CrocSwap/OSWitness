/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SeqView
/-!
# Proof of `SeqViewSound` (B6; Doug D1678)

`seqViewSound` proves the spine obligation for every contract and deployment, from the two trusted
premises; `v1SeqView_linux` is it at the real v1 instance. G1 (a cycle is not an environment step:
`SCRun`) and G2 (an environment step keeps the registers: `EnvAtomicStep`) are in the premise.

The proof is one induction over the sequential run (`seqView_core`): an environment step is
prepended to the next own step's `EnvChain` (`ownStep_env`), and an own step (a cycle or a kernel
event) closes one `OwnStep`. Kernel states of the view: `k0`, then the kernel state after each own
step. The environment steps after the last own step give the final output.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- One step of the run from kernel state `ka` to `kb`, as the view sees it. -/
def StepOK (tid : O.Tid) (ka kb : O.K) (st : RunStep) : Prop :=
  (st.env = true ∧ D.envEffects ka tid (userSide st.pre) kb (userSide st.post) ∧
    st.post.regs = st.pre.regs ∧ O.threads.saved kb tid = O.threads.saved ka tid) ∨
  (st.env = false ∧ ((SailCycleV42 real st.pre st.post ∧ st.pre.regs.PSTATE.EL = 0#2 ∧
      st.post.regs.PSTATE.EL = 0#2 ∧ kb = ka) ∨
    (∃ t, EntryStep real st.pre t ∧ O.Event st.pre t ka tid (.resume st.post tid kb)) ∨
    (∃ t, EntryStep real st.pre t ∧ O.Event st.pre t ka tid (.block kb) ∧ st.post = t) ∨
    (st.pre.regs.PSTATE.EL ≠ 0#2 ∧ ∃ r r', O.threads.saved ka tid = some r ∧ WakeRegs r r' ∧
      O.ReturnAs ⟨r', (userSide st.pre).map, (userSide st.pre).mem⟩ ka tid
        (.resume st.post tid kb))))

/-- Non-vacuity of the trusted `WakeStep` (burn-3 LOW): wherever the kernel's return to a blocked
thread at its saved registers is admitted (`ReturnAs`), the run step that makes it is a `WakeStep`
(footprint the changed bytes, registers exactly the saved ones). With `ReturnAs` from any
admitted resume (e.g. `v1_resume_nonvacuous`'s `resumeInv`), the wake arm has a transition. -/
theorem wakeStep_admits {k k' : O.K} {st : RunStep} {r : UserRegs} (henv : st.env = false)
    (hk : st.kind = .atomic (Changed st) (Changed st) (fun _ => False) none)
    (hel : st.pre.regs.PSTATE.EL ≠ 0#2) (hs : O.threads.saved k (tidOf st.n) = some r)
    (hra : O.ReturnAs ⟨r, (userSide st.pre).map, (userSide st.pre).mem⟩ k (tidOf st.n)
      (.resume st.post (tidOf st.n) k')) :
    WakeStep O tidOf k k' st :=
  ⟨henv, _, _, _, hk, hel, r, r, hs, .inl rfl, hra, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ h => h⟩

theorem ownStep_env {tid : O.Tid} {k k₁ kb : O.K} {s q q' b : State} (h₁ : SameRM s q)
    (h₂ : D.envEffects k tid (userSide q) k₁ (userSide q')) (h₃ : q'.regs = q.regs)
    (h₄ : O.threads.saved k₁ tid = O.threads.saved k tid)
    (h : OwnStep O real D tid k₁ q' kb b) : OwnStep O real D tid k s kb b := by
  obtain ⟨kp, p, hc, hr⟩ := h
  exact ⟨kp, p, .env h₁ h₂ h₃ h₄ hc, hr⟩

theorem threadStates_cons (st : RunStep) (rest : List RunStep) (n : Nat) :
    threadStates (st :: rest) n =
      if st.n = n ∧ st.env = false then st.post :: threadStates rest n else threadStates rest n := by
  by_cases h : st.n = n ∧ st.env = false
  · simp [threadStates, List.filter_cons, h]
  · rw [if_neg h]
    have : (st.n == n && !st.env) = false := by
      cases he : st.env <;> simp_all
    simp [threadStates, List.filter_cons, this]

/-- The core induction. -/
theorem seqView_core (tid : O.Tid) (main : Nat) (seq : List RunStep) :
    ∀ (ks : List O.K) (s : State) (k : O.K),
    ks.length = seq.length + 1 → ks[0]? = some k →
    (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.n = main) →
    (∀ (i : Nat) (st : RunStep) (ka kb : O.K), seq[i]? = some st → ks[i]? = some ka →
      ks[i + 1]? = some kb → StepOK O real D tid ka kb st) →
    (∀ (i : Nat) (a b : RunStep), seq[i]? = some a → seq[i + 1]? = some b → SameRM a.post b.pre) →
    (∀ st : RunStep, seq[0]? = some st → SameRM s st.pre) →
    ∃ ks' : List O.K, ks'.length = (threadStates seq main).length + 1 ∧ ks'[0]? = some k ∧
      (∀ (i : Nat) (a b : State) (ka kb : O.K), (s :: threadStates seq main)[i]? = some a →
        (threadStates seq main)[i]? = some b → ks'[i]? = some ka → ks'[i + 1]? = some kb →
        OwnStep O real D tid ka a kb b) ∧
      ∃ kl sl kf p, ks'[(threadStates seq main).length]? = some kl ∧
        (s :: threadStates seq main)[(threadStates seq main).length]? = some sl ∧
        EnvChain O D tid kl sl kf p ∧ ks[seq.length]? = some kf := by
  induction seq with
  | nil =>
    intro ks s k _ hk _ _ _ _
    refine ⟨[k], by simp [threadStates], by simp, ?_, k, s, k, s, by simp [threadStates],
      by simp [threadStates], .done ⟨rfl, rfl⟩, by simpa using hk⟩
    intro i a b ka kb _ hb
    simp [threadStates] at hb
  | cons st rest ih =>
    intro ks s k hl hk hn hs hc hf
    match ks, hl, hk with
    | k' :: k1 :: ks1, hl, hk =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    have hst := hs 0 st k' k1 rfl rfl rfl
    have hfst := hf st rfl
    obtain ⟨ks'', hl'', hk'', hown, kl, sl, kf, pl, hkl, hsl, hcl, hkf⟩ := ih (k1 :: ks1) st.post k1 (by simpa using hl) rfl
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
      refine ⟨k' :: r, by simpa using hl'', rfl, ?_, ?_⟩
      rotate_left
      · cases hn' : (threadStates rest main).length with
        | zero =>
          rw [hn'] at hkl hsl
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hkl hsl
          subst hkl hsl
          exact ⟨k', s, kf, pl, by simp, by simp, .env hfst heff.1 heff.2.1 heff.2.2 hcl, by simpa using hkf⟩
        | succ m =>
          rw [hn'] at hkl hsl
          exact ⟨kl, sl, kf, pl, by simpa using hkl, by simpa using hsl, hcl, by simpa using hkf⟩
      intro i a b ka kb ha hb hka hkb
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hka
        subst ha hka
        exact ownStep_env O real D hfst heff.1 heff.2.1 heff.2.2 (hown 0 st.post b k1 kb rfl hb rfl hkb)
      | succ i =>
        exact hown (i + 1) a b ka kb (by simpa using ha) hb hka hkb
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
      refine ⟨k' :: ks'', by simp [hl''], rfl, ?_,
        kl, sl, kf, pl, by simpa using hkl, by simpa using hsl, hcl, by simpa using hkf⟩
      intro i a b ka kb ha hb hka hkb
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

/-- **`SeqViewSound`**, for every contract and deployment. -/
theorem seqViewSound (main : Nat) : SeqViewSound O real D tidOf main := by
  intro single trust x hx
  obtain ⟨k0, seq, ks, kf, hL, ⟨hl, hk0, hsc, hsa, hn, hsp, hck, hcel⟩, hys, hkf, hout⟩ :=
    trust x hx (single x hx)
  obtain ⟨hstep, hmem0, hmemc, hregc⟩ := hsc
  have hL' := hL
  obtain ⟨s0, hs0, -⟩ := hL'
  have hsteps : ∀ (i : Nat) (st : RunStep) (ka kb : O.K), seq[i]? = some st → ks[i]? = some ka →
      ks[i + 1]? = some kb → StepOK O real D (tidOf main) ka kb st := by
    intro i st ka kb h ha hb
    have hnm := hn i st h
    have hi := hstep i st h
    cases hkind : st.kind with
    | cycle =>
      rw [hkind] at hi
      have := hck i st ka h hkind ha
      rw [hb] at this
      cases this
      have hel := hcel i st h hkind
      exact .inr ⟨hi.1, .inl ⟨hi.2, hel.1, hel.2, rfl⟩⟩
    | atomic r w y sp =>
      rw [hkind] at hi
      obtain ⟨⟨k, k', hk, hk', hor⟩, -⟩ := hi
      rw [ha] at hk; rw [hb] at hk'
      cases hk; cases hk'
      rcases hor with ⟨henv, -, -, -, -, -, t, hE, hev, -⟩ |
          ⟨henv, -, -, -, -, hel, r, r', hsv, hw, hra, -⟩ |
          ⟨henv, -, -, -, -, heff, -, -, hregs, hsv, -⟩
      · rw [hnm] at hev
        rcases hev with hev | ⟨hev, hpost⟩
        · exact .inr ⟨henv, .inr (.inl ⟨t, hE, hev⟩)⟩
        · exact .inr ⟨henv, .inr (.inr (.inl ⟨t, hE, hev, hpost⟩))⟩
      · rw [hnm] at hsv hra
        exact .inr ⟨henv, .inr (.inr (.inr ⟨hel, r, r', hsv, hw, hra⟩))⟩
      · rw [hnm] at heff hsv
        exact .inl ⟨henv, heff, hregs, hsv⟩
  obtain ⟨ks', hl', hk', hown, kl, sl, kf', pl, hkl, hsl, hcl, hkf'⟩ := seqView_core O real D (tidOf main) main seq ks
    { s0 with mem := x.init } k0 hl hk0 hn hsteps
    (fun i a b ha hb => by
      have hm := hmemc i a b ha hb
      have hr := hregc i (i + 1) a b ha hb (by omega) (by rw [hn i a ha, hn (i + 1) b hb])
        (fun m c h1 h2 _ => absurd h2 (by omega))
      exact ⟨hr.symm, hm.symm⟩)
    (fun st h => by
      have hr := hsa.1 0 st s0 h (by rw [hn 0 st h]; exact hs0) (fun m c h1 _ => absurd h1 (by omega))
      exact ⟨hr.symm, (hmem0 st h).symm⟩)
  have hprev : ∀ i s, ({ s0 with mem := x.init } :: threadStates seq main)[i]? = some s →
      prevState x main (threadStates seq main) i = some s := by
    intro i s h
    cases i with
    | zero => simpa [prevState, hs0] using h
    | succ i => simpa [prevState] using h
  have hlast : kf' = kf := by
    rw [List.getLast?_eq_getElem?, hl] at hkf
    simp only [Nat.add_sub_cancel] at hkf
    rw [hkf] at hkf'
    exact (Option.some.inj hkf').symm
  subst hlast
  refine ⟨k0, threadStates seq main, ks', hL, hys, hl', hk', ?_,
    kl, sl, kf', pl, hkl, hprev _ _ hsl, hcl, hout⟩
  intro i s s' k k' hp hy hka hkb
  refine hown i s s' k k' ?_ hy hka hkb
  cases i with
  | zero => simp [prevState, hs0] at hp; simp [hp]
  | succ i => simpa [prevState] using hp

section V1
open OSWitness.Deploy.V1 OSWitness.Linux

/-- P6, at the real v1 instance (`linuxOS`, `v1Deploy`, `tidOf = id`): every execution has a v1
sequential view, under the two trusted premises (with G1). -/
theorem v1SeqView_linux (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (path : List UInt8) (fp : State → List Buffer) (lf) (chip : OSWitness.Chip.ChipAssumptions)
    (agree : chip.AgreeOn OSWitness.Deploy.V1.v1Placement.cpus) (mt) (Executes : RealRun → Prop)
    (main : Nat)
    (single : ExecSingleThread (OSWitness.Linux.linuxOS vvar vdso fa)
      (OSWitness.Deploy.V1.v1Deploy (OSWitness.Linux.linuxOS vvar vdso fa) path fp lf chip agree mt
        Executes) main)
    (trust : Trust (OSWitness.Linux.linuxOS vvar vdso fa) real
      (OSWitness.Deploy.V1.v1Deploy (OSWitness.Linux.linuxOS vvar vdso fa) path fp lf chip agree mt
        Executes) id main)
    (x : RealRun) (hx : Executes x) :
    SeqViewV1 (OSWitness.Linux.linuxOS vvar vdso fa) real
      (OSWitness.Deploy.V1.v1Deploy (OSWitness.Linux.linuxOS vvar vdso fa) path fp lf chip agree mt
        Executes) id main x :=
  seqViewSound _ real _ id main single trust x hx

end V1

end OSWitness.Standard
end
