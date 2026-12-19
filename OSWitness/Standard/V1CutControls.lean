/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutLink
import OSWitness.Standard.V1SingleThreadControls

/-! Controls for projection through a trailing environment action. -/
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

theorem oneEnvironmentLink
    (henv : ∀ k tid u l v, EnvStep (linuxOS vvar vdso fa) k tid u l v → D.envEffects k tid u l v)
    (pol : Policy fa filters) :
    ∃ s k x, ∃ h : History, h.seq.length = 1 ∧ (∀ (i : Nat) (a : RunStep),
      h.seq[i]? = some a → a.env = true) ∧
      LinkFromCut vvar vdso fa real D id 0 (fun _ _ _ => False) s k x h (fun _ => none) none := by
  obtain ⟨s, k, x, h, cut, obs, law, len, _, _, env, last, out⟩ :=
    oneEnvironmentData vvar vdso fa real D henv filters pol
  refine ⟨s, k, x, h, len, env, obs.project law pol cut ?_ ?_⟩
  · intro i a ha
    have step := obs.sc.1 i a ha
    unfold Label
    cases hk : a.kind with
    | cycle =>
      rw [hk] at step
      have bad := step.1
      simp [env i a ha] at bad
    | atomic => rfl
  · intro l _ hl _
    have eq := Option.some.inj (hl.symm.trans last)
    subst l
    exact out

variable {O : OSContract} {tid : O.Tid} {kf : O.K} {s : State}
  {effects : O.K → O.Tid → Stop → Prop} {z : Stop}

theorem reject_wrong_stop (bad : ¬ SameRM s z.pre) :
    ¬ Endpoint O real tid effects kf s x (some z) := fun e => bad e.1

theorem reject_hidden_write {a : Nat} (away : ¬ z.writes a)
    (diff : z.finalMem[a]? ≠ z.pre.mem[a]?) :
    ¬ Endpoint O real tid effects kf s x (some z) :=
  fun e => diff (e.2.2.2.1 a away)

theorem reject_output_erasure (e : Endpoint O real tid effects kf s x (some z))
    (diff : O.Output kf ≠ z.output) : O.Output kf ≠ x.output :=
  fun he => diff (e.eraseOutput.mp he)

/-- KeepsOutput imposes no condition on terminal bytes. -/
theorem terminal_no_record (reason : Termination) :
    ∀ l, (EventOutcome.terminal (K := O.K) (Tid := O.Tid) reason).kOf = some l →
      O.Output l = O.Output kf := by
  intro l h
  cases h

end OSWitness.Standard.V1ProcessFrame
end
