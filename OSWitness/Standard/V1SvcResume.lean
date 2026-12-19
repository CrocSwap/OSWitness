/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutLink

/-! D2656 close-out C6 · an occupied history with a genuine exception AND a return to EL0: an
EL0 cycle `s → s1`, a kernel event at the entry `s1 → t` that resumes thread `0` at `s2` with
record `l` (an allowed call, a fault or an interrupt), then an EL0 cycle `s2 → s3`. Generic like
`oneCycleSvcStop`: the cycles, the entry and the event are hypotheses, and the program instance
supplies them. The kernel step's access sets are the call footprint plus the changed bytes. A
witness only; the run is the synthetic `svcResumeRun`. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-- The kernel step `s1 → s2` at entry `t`, with the call footprint and the changed bytes. -/
def svcStep (s1 t s2 : State) : RunStep :=
  let O := linuxOS vvar vdso fa
  let svc := SvcEntry s1 t
  let nr := callNr (userSide t)
  let args := callArgs (userSide t)
  ⟨0, false, .atomic
    (fun p => (svc ∧ BufPA s1 (O.calls.readsOf nr args) p) ∨ s2.mem[p]? ≠ s1.mem[p]?)
    (fun p => (svc ∧ BufPA s1 (O.calls.writesOf nr args) p) ∨ s2.mem[p]? ≠ s1.mem[p]?)
    (fun p => svc ∧ BufPA s1 (O.calls.syncOf nr args) p) none, s1, s2⟩

/-- Cycle, kernel event, cycle. -/
def svcResumeSeq (s s1 t s2 s3 : State) : List RunStep :=
  [⟨0, false, .cycle, s, s1⟩, svcStep vvar vdso fa s1 t s2, ⟨0, false, .cycle, s2, s3⟩]

/-- The run from `s`, recording `s1, s2, s3` for thread `0`, with the output of `l`. -/
def svcResumeRun (s s1 s2 s3 : State) (l : LinuxK) : RealRun where
  init := s.mem
  start := fun n => if n = 0 then some s else none
  states := fun n => if n = 0 then [s1, s2, s3] else []
  output := (linuxOS vvar vdso fa).Output l

/-- The history: user, entry `t`, user; records `k, k, l, l`; no birth. -/
def svcResumeHistory (s s1 t s2 s3 : State) (k l : LinuxK) : History :=
  ⟨svcResumeSeq vvar vdso fa s s1 t s2 s3, [k, k, l, l],
    fun i => if i = 1 then .entry t else .user, fun _ _ => False⟩

variable {vvar vdso fa} {real : Type} [SailReal real]

/-- **D2656 C6.** An EL0 cycle, a kernel event that returns to EL0, and an own cycle after the
return form an observed cut history with the local laws, and with aligned labels its link facts
(single thread, no birth, `SeqRunK`, boundaries and one indexed view ending live at the output of
`l`). The event is `.resume s2 0 l`; `l` keeps the filters and mode (`Frame`, from the policy). -/
theorem svcResume (D : DeploymentConstraints (linuxOS vvar vdso fa)) (filters : List (List Nat))
    (pol : Policy fa filters) (atomicOK : Nat → RunStep → Prop)
    (effects : LinuxK → Nat → Stop → Prop) (k l : LinuxK) (thr : k.threads = [0])
    (inst : k.seccompFilters = filters) (mode : k.seccompStrict = false)
    {s s1 t s2 s3 : State}
    (cyc1 : SailCycleV42 real s s1) (e0 : s.regs.PSTATE.EL = 0#2) (e1 : s1.regs.PSTATE.EL = 0#2)
    (entry : EntryStep real s1 t)
    (ev : (linuxOS vvar vdso fa).Event s1 t k (0 : Nat) (.resume s2 (0 : Nat) l))
    (ok : atomicOK 1 (svcStep vvar vdso fa s1 t s2))
    (cyc3 : SailCycleV42 real s2 s3) (e2 : s2.regs.PSTATE.EL = 0#2) (e3 : s3.regs.PSTATE.EL = 0#2)
    (f : Labels) (lab : Aligned (svcResumeSeq vvar vdso fa s s1 t s2 s3) f) :
    Observed real atomicOK s k 0 (svcResumeRun vvar vdso fa s s1 s2 s3 l)
      (svcResumeHistory vvar vdso fa s s1 t s2 s3 k l) ∧
    Ystep vvar vdso fa real D id (svcResumeHistory vvar vdso fa s s1 t s2 s3 k l) ∧
    Cut id 0 filters (svcResumeRun vvar vdso fa s s1 s2 s3 l) k
      (svcResumeSeq vvar vdso fa s s1 t s2 s3) ∧
    LinkFromCut vvar vdso fa real D id 0 effects s k (svcResumeRun vvar vdso fa s s1 s2 s3 l)
      (svcResumeHistory vvar vdso fa s s1 t s2 s3 k l) f none := by
  let x := svcResumeRun vvar vdso fa s s1 s2 s3 l
  let h := svcResumeHistory vvar vdso fa s s1 t s2 s3 k l
  have obs : Observed real atomicOK s k 0 x h := by
    refine ⟨rfl, by simp [x, svcResumeRun], ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
    · intro i a ha
      match i, ha with
      | 0, ha =>
        simp [h, svcResumeHistory, svcResumeSeq] at ha
        subst ha
        exact ⟨rfl, cyc1⟩
      | 1, ha =>
        simp [h, svcResumeHistory, svcResumeSeq] at ha
        subst ha
        refine ⟨ok, fun p hp => ?_⟩
        simp only [not_or] at hp
        exact Classical.not_not.mp hp.2
      | 2, ha =>
        simp [h, svcResumeHistory, svcResumeSeq] at ha
        subst ha
        exact ⟨rfl, cyc3⟩
      | _ + 3, ha => simp [h, svcResumeHistory, svcResumeSeq] at ha
    · intro a ha
      simp [h, svcResumeHistory, svcResumeSeq] at ha
      subst ha
      rfl
    · intro i a b ha hb
      match i, ha, hb with
      | 0, ha, hb =>
        simp [h, svcResumeHistory, svcResumeSeq] at ha hb
        subst ha hb
        rfl
      | 1, ha, hb =>
        simp [h, svcResumeHistory, svcResumeSeq] at ha hb
        subst ha hb
        rfl
      | _ + 2, _, hb => simp [h, svcResumeHistory, svcResumeSeq] at hb
    · intro i j a b ha hb hij _ none
      match i, j, ha, hb with
      | 0, 1, ha, hb =>
        simp [h, svcResumeHistory, svcResumeSeq] at ha hb
        subst ha hb
        rfl
      | 1, 2, ha, hb =>
        simp [h, svcResumeHistory, svcResumeSeq] at ha hb
        subst ha hb
        rfl
      | 0, 2, ha, _ =>
        simp [h, svcResumeHistory, svcResumeSeq] at ha
        subst ha
        exact absurd rfl (none 1 (svcStep vvar vdso fa s1 t s2) (by omega) (by omega) rfl)
      | 0, 0, _, _ => omega
      | 1, 0, _, _ => omega
      | 1, 1, _, _ => omega
      | 2, 0, _, _ => omega
      | 2, 1, _, _ => omega
      | 2, 2, _, _ => omega
      | _ + 3, _, ha, _ => simp [h, svcResumeHistory, svcResumeSeq] at ha
      | _, _ + 3, _, hb => simp [h, svcResumeHistory, svcResumeSeq] at hb
    · intro i m
      simp only [h, svcResumeHistory, false_iff, not_exists, not_and]
      intro st hst sp
      match i, hst with
      | 0, hst => simp [svcResumeSeq] at hst; subst hst; simp [RunStep.spawns] at sp
      | 1, hst => simp [svcResumeSeq] at hst; subst hst; simp [RunStep.spawns, svcStep] at sp
      | 2, hst => simp [svcResumeSeq] at hst; subst hst; simp [RunStep.spawns] at sp
      | _ + 3, hst => simp [svcResumeSeq] at hst
  have law : Ystep vvar vdso fa real D id h := by
    intro i a m n ha hm hn
    match i, ha, hm, hn with
    | 0, ha, hm, hn =>
      simp [h, svcResumeHistory, svcResumeSeq] at ha hm hn
      subst ha hm hn
      exact ⟨rfl, rfl, e0, e1⟩
    | 1, ha, hm, hn =>
      simp [h, svcResumeHistory, svcResumeSeq] at ha hm hn
      subst ha hm hn
      refine ⟨rfl, entry, .inl ev, _, _, _, none, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
        fun _ => Iff.rfl, nofun⟩
    | 2, ha, hm, hn =>
      simp [h, svcResumeHistory, svcResumeSeq] at ha hm hn
      subst ha hm hn
      exact ⟨rfl, rfl, e2, e3⟩
    | _ + 3, ha, _, _ => simp [h, svcResumeHistory, svcResumeSeq] at ha
  have cut : Cut id 0 filters x k h.seq := by
    refine ⟨thr, inst, mode, ⟨s, by simp [x, svcResumeRun]⟩, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro i u hu
      by_cases hi : i = 0
      · simp [thr, hi]
      · simp [x, svcResumeRun, hi] at hu
    · exact fun _ _ _ _ _ _ eq => eq
    · intro i a u ha hu prior
      match i, ha with
      | 0, ha =>
        simp [h, svcResumeHistory, svcResumeSeq] at ha
        subst ha
        simp [x, svcResumeRun] at hu
        subst hu
        rfl
      | 1, ha | 2, ha =>
        simp [h, svcResumeHistory, svcResumeSeq] at ha
        subst ha
        exact absurd rfl (prior 0 ⟨0, false, .cycle, s, s1⟩ (by omega) rfl)
      | _ + 3, ha => simp [h, svcResumeHistory, svcResumeSeq] at ha
    · intro j a ha hu
      match j, ha with
      | 0, ha | 1, ha | 2, ha =>
        simp [h, svcResumeHistory, svcResumeSeq, svcStep] at ha
        subst ha
        simp [x, svcResumeRun] at hu
      | _ + 3, ha => simp [h, svcResumeHistory, svcResumeSeq] at ha
    · intro n
      by_cases hn : n = 0
      · subst hn
        simp [threadStates, h, svcResumeHistory, svcResumeSeq, svcStep, x, svcResumeRun]
      · simp [threadStates, h, svcResumeHistory, svcResumeSeq, svcStep, x, svcResumeRun, hn,
          Ne.symm hn]
  have last : EndingAt vvar vdso fa real (id 0) effects s x h none := by
    intro l' t' hl _
    simp [h, svcResumeHistory, svcResumeSeq] at hl
    subst hl
    rfl
  exact ⟨obs, law, cut, obs.project law pol cut lab last⟩

end OSWitness.Standard.V1ProcessFrame
end
