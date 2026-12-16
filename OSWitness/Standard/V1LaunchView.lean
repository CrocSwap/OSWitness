/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.Statements
/-!
# A run that stops at launch has a v1 sequential view (TrustV witness, piece W6b)

`launchRun s k0 main` is the single-thread run whose main thread starts at `s` (initial physical
memory `s.mem`) and takes no step, with the output of the launch kernel state `k0`. If `k0` is a launch
kernel state for `s`, the run has the sequential view with no own steps (`ys = []`, `ks = [k0]`), and
its only view state (`prevState … 0`) is `s` itself. Used by the card's `TrustV` non-vacuity witness:
there the card entry state is the launch state, so no Sail cycle has to be evaluated.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1LaunchView
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- The run that starts thread `main` at `s` and stops there. -/
def launchRun (s : State) (k0 : O.K) (main : Nat) : RealRun where
  init := s.mem
  start := fun n => if n = main then some s else none
  states := fun _ => []
  output := O.Output k0

theorem launchRun_prevState_zero (s : State) (k0 : O.K) (main : Nat) :
    prevState (launchRun O s k0 main) main [] 0 = some s := by
  simp [prevState, launchRun]

theorem launchRun_prevState_succ (s : State) (k0 : O.K) (main i : Nat) :
    prevState (launchRun O s k0 main) main [] (i + 1) = none := by
  simp [prevState]

/-- The only view state of `launchRun` is its start state. -/
theorem launchRun_prevState {s : State} {k0 : O.K} {main i : Nat} {t : State}
    (h : prevState (launchRun O s k0 main) main [] i = some t) : i = 0 ∧ t = s := by
  cases i with
  | zero => rw [launchRun_prevState_zero] at h; exact ⟨rfl, (Option.some.inj h).symm⟩
  | succ i => rw [launchRun_prevState_succ] at h; cases h

theorem launchRun_singleThread (s : State) (k0 : O.K) (main : Nat) :
    SingleThread main (launchRun O s k0 main) := by
  intro n hn; simp [launchRun, hn]

/-- **W6b.** A run that stops at a launch state has the v1 sequential view with no own steps. -/
theorem launchRun_seqViewData {s : State} {k0 : O.K} {main : Nat}
    (hl : O.launch.init s k0 (tidOf main)) :
    SeqViewV1Data O real D tidOf main (launchRun O s k0 main) k0 [] [k0] := by
  refine ⟨⟨s, by simp [launchRun], hl⟩, by simp [launchRun], rfl, rfl, ?_, ?_⟩
  · intro i _ _ _ _ _ hy; simp at hy
  · exact ⟨k0, s, k0, s, rfl, launchRun_prevState_zero O s k0 main, .done ⟨rfl, rfl⟩, rfl⟩

theorem launchRun_seqView {s : State} {k0 : O.K} {main : Nat}
    (hl : O.launch.init s k0 (tidOf main)) :
    SeqViewV1 O real D tidOf main (launchRun O s k0 main) :=
  seqViewV1_of_data O real D tidOf (launchRun_seqViewData O real D tidOf hl)

end OSWitness.Standard.V1LaunchView
end
