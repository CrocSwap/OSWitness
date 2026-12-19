/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutLink
public import OSWitness.Standard.V1SealK

/-! D2656 O3 · a history of EL0 user cycles with no kernel event, for the joint witness.
The cycles are hypotheses (`UserChain`). The program instance supplies them downstream, with
the cycle labels. The run is the synthetic `userRun`: one thread, no asynchronous event, the
output of the seal record. A witness only (non-vacuity). The universal claim is the link. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The cycle steps of thread 0 from `s` through the states `ss`. -/
def userSteps : State → List State → List RunStep
  | _, [] => []
  | p, q :: rest => ⟨0, false, .cycle, p, q⟩ :: userSteps q rest

/-- Consecutive whole EL0 Sail cycles from `s` through `ss`. -/
inductive UserChain (real : Type) [SailReal real] : State → List State → Prop
  | nil (s : State) : UserChain real s []
  | cons {p q : State} {rest : List State} : SailCycleV42 real p q →
      p.regs.PSTATE.EL = 0#2 → q.regs.PSTATE.EL = 0#2 → UserChain real q rest →
      UserChain real p (q :: rest)

/-- The run that starts at `s`, records the states `ss` of thread 0 and keeps the output of
`k`. -/
def userRun (O : OSContract) (s : State) (ss : List State) (k : O.K) : RealRun where
  init := s.mem
  start := fun n => if n = 0 then some s else none
  states := fun n => if n = 0 then ss else []
  output := O.Output k

/-- The history: every action a user cycle, the record `k` at every boundary, no birth. -/
def userHistory (s : State) (ss : List State) (k : LinuxK) : History :=
  ⟨userSteps s ss, List.replicate (ss.length + 1) k, fun _ => .user, fun _ _ => False⟩

variable {real : Type} [SailReal real]

theorem userSteps_length : ∀ (s : State) (ss : List State), (userSteps s ss).length = ss.length
  | _, [] => rfl
  | _, _ :: rest => by simp [userSteps, userSteps_length _ rest]

theorem userSteps_get : ∀ {s : State} {ss : List State}, UserChain real s ss →
    ∀ {i : Nat} {a : RunStep}, (userSteps s ss)[i]? = some a →
    a.n = 0 ∧ a.env = false ∧ a.kind = .cycle ∧ SailCycleV42 real a.pre a.post ∧
      a.pre.regs.PSTATE.EL = 0#2 ∧ a.post.regs.PSTATE.EL = 0#2
  | _, [], _, _, _, h => by simp [userSteps] at h
  | _, _ :: _, .cons cyc e0 e1 rest, i, a, h => by
    cases i with
    | zero =>
      simp [userSteps] at h
      subst h
      exact ⟨rfl, rfl, rfl, cyc, e0, e1⟩
    | succ i => exact userSteps_get rest (by simpa [userSteps] using h)

theorem userSteps_first : ∀ {s : State} {ss : List State} {a : RunStep},
    (userSteps s ss)[0]? = some a → a.pre = s
  | _, [], _, h => by simp [userSteps] at h
  | _, _ :: _, _, h => by simp [userSteps] at h; subst h; rfl

theorem userSteps_next : ∀ {s : State} {ss : List State} {i : Nat} {a b : RunStep},
    (userSteps s ss)[i]? = some a → (userSteps s ss)[i + 1]? = some b → b.pre = a.post
  | _, [], _, _, _, h, _ => by simp [userSteps] at h
  | _, [_], 0, _, _, _, hb => by simp [userSteps] at hb
  | _, _ :: _ :: _, 0, _, _, ha, hb => by
    simp [userSteps] at ha hb
    subst ha hb
    rfl
  | _, _ :: rest, i + 1, _, _, ha, hb =>
    userSteps_next (ss := rest) (by simpa [userSteps] using ha) (by simpa [userSteps] using hb)

theorem userSteps_threadStates : ∀ (s : State) (ss : List State) (n : Nat),
    threadStates (userSteps s ss) n = if n = 0 then ss else []
  | _, [], n => by by_cases h : n = 0 <;> simp [threadStates, userSteps, h]
  | _, q :: rest, n => by
    have ih := userSteps_threadStates q rest n
    by_cases h : n = 0
    · subst h
      simp only [threadStates, userSteps] at ih ⊢
      simp [ih]
    · simp only [threadStates, userSteps] at ih ⊢
      simp [ih, h, Ne.symm h]

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}

/-- **D2656 O3.** A chain of EL0 user cycles from `s`, read through the record `k` of a sealed
single-thread process (thread 0, the filters installed, filter mode), is an observed cut
history with the local laws and the cut facts. With aligned labels its link facts follow
(`Observed.project`): single thread, no birth, the sequential run, the boundaries and one
indexed view ending live at the output of `k`. -/
theorem allUser (D : DeploymentConstraints (linuxOS vvar vdso fa)) (filters : List (List Nat))
    (pol : Policy fa filters) (atomicOK : Nat → RunStep → Prop)
    (effects : LinuxK → Nat → Stop → Prop)
    (k : LinuxK) (thr : k.threads = [0]) (inst : k.seccompFilters = filters)
    (mode : k.seccompStrict = false) {s : State} {ss : List State}
    (chain : UserChain real s ss) (f : Labels) (lab : Aligned (userSteps s ss) f) :
    Observed real atomicOK s k 0 (userRun (linuxOS vvar vdso fa) s ss k) (userHistory s ss k) ∧
    Ystep vvar vdso fa real D id (userHistory s ss k) ∧
    Cut id 0 filters (userRun (linuxOS vvar vdso fa) s ss k) k (userSteps s ss) ∧
    LinkFromCut vvar vdso fa real D id 0 effects s k (userRun (linuxOS vvar vdso fa) s ss k)
      (userHistory s ss k) f none := by
  let x := userRun (linuxOS vvar vdso fa) s ss k
  let h := userHistory s ss k
  have len : h.ks.length = h.seq.length + 1 := by
    simp [h, userHistory, userSteps_length]
  have ks_at : ∀ {i : Nat} {l : LinuxK}, h.ks[i]? = some l → l = k := by
    intro i l hl
    simp only [h, userHistory, List.getElem?_replicate] at hl
    split at hl
    · exact (Option.some.inj hl).symm
    · cases hl
  have obs : Observed real atomicOK s k 0 x h := by
    refine ⟨rfl, by simp [x, userRun], ⟨?_, ?_, ?_, ?_⟩, ?_, len, ?_⟩
    · intro i a ha
      obtain ⟨_, he, hc, cyc, _⟩ := userSteps_get chain ha
      rw [hc]
      exact ⟨he, cyc⟩
    · intro a ha
      rw [userSteps_first ha]
    · intro i a b ha hb
      rw [userSteps_next ha hb]
    · intro i j a b ha hb hij _ none
      have ha0 := (userSteps_get chain ha).1
      by_cases hj : j = i + 1
      · subst hj
        rw [userSteps_next ha hb]
      · have hlt : i + 1 < (userSteps s ss).length := by
          have : j < (userSteps s ss).length := (List.getElem?_eq_some_iff.mp hb).choose
          omega
        have hc := List.getElem?_eq_getElem hlt
        exact absurd (ha0.trans (userSteps_get chain hc).1.symm).symm
          (none (i + 1) _ (by omega) (by omega) hc)
    · simp [h, userHistory]
    · intro i m
      simp only [h, userHistory, false_iff, not_exists, not_and]
      intro st hst sp
      have hc := (userSteps_get chain hst).2.2.1
      simp [RunStep.spawns, hc] at sp
  have law : Ystep vvar vdso fa real D id h := by
    intro i a m n ha hm hn
    obtain ⟨_, _, hc, _, e0, e1⟩ := userSteps_get chain ha
    rw [ks_at hm, ks_at hn]
    exact ⟨hc, rfl, e0, e1⟩
  have cut : Cut id 0 filters x k h.seq := by
    refine ⟨thr, inst, mode, ⟨s, by simp [x, userRun]⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro i u hu
      by_cases hi : i = 0
      · simp [thr, hi]
      · simp [x, userRun, hi] at hu
    · exact fun _ _ _ _ _ _ eq => eq
    · intro i a u ha hu prior
      have ha0 := (userSteps_get chain ha).1
      rw [ha0] at hu
      simp [x, userRun] at hu
      subst hu
      cases i with
      | zero => rw [userSteps_first ha]
      | succ i =>
        have hlt : i < (userSteps s ss).length := by
          have : i + 1 < (userSteps s ss).length := (List.getElem?_eq_some_iff.mp ha).choose
          omega
        have hc := List.getElem?_eq_getElem hlt
        exact absurd ((userSteps_get chain hc).1.trans ha0.symm)
          (prior i _ (by omega) hc)
    · intro j a ha hu
      rw [(userSteps_get chain ha).1] at hu
      simp [x, userRun] at hu
    · intro n
      show List.map userSide (threadStates (userSteps s ss) n) = _
      rw [userSteps_threadStates]
      by_cases hn : n = 0 <;> simp [x, userRun, hn]
  have last : EndingAt vvar vdso fa real (id 0) effects s x h none := by
    intro l t hl _
    rw [ks_at hl]
    rfl
  exact ⟨obs, law, cut, obs.project law pol cut lab last⟩

/-- **D2656 O3 at the seal record.** `allUser` at `sealK p`: the record facts are `sealK`'s, and the
filter program is `p.filter`. -/
theorem allUserSeal (D : DeploymentConstraints (linuxOS vvar vdso fa)) (p : SealK.Pins)
    (pol : Policy fa [p.filter]) (atomicOK : Nat → RunStep → Prop)
    (effects : LinuxK → Nat → Stop → Prop) {s : State} {ss : List State}
    (chain : UserChain real s ss) (f : Labels) (lab : Aligned (userSteps s ss) f) :
    Observed real atomicOK s (SealK.sealK p) 0 (userRun (linuxOS vvar vdso fa) s ss (SealK.sealK p))
      (userHistory s ss (SealK.sealK p)) ∧
    Ystep vvar vdso fa real D id (userHistory s ss (SealK.sealK p)) ∧
    Cut id 0 [p.filter] (userRun (linuxOS vvar vdso fa) s ss (SealK.sealK p)) (SealK.sealK p)
      (userSteps s ss) ∧
    LinkFromCut vvar vdso fa real D id 0 effects s (SealK.sealK p)
      (userRun (linuxOS vvar vdso fa) s ss (SealK.sealK p)) (userHistory s ss (SealK.sealK p)) f none :=
  allUser D [p.filter] pol atomicOK effects (SealK.sealK p) rfl rfl rfl chain f lab

end OSWitness.Standard.V1ProcessFrame
end
