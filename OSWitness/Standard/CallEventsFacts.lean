/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.CallEvents
@[expose] public noncomputable section
namespace OSWitness.Standard.Call
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}

/-- `Terminal` is absorbing: an ended run has no step. -/
theorem callStep_terminal_absorbing {tid : O.Tid} {x y : CallSt O.K} (hx : Terminal x) :
    ¬ CallStep O real D tid x y := by
  intro h
  cases h with
  | own _ => exact hx
  | term _ _ _ _ => exact hx

/-- Fixed test. Each ending of `TerminalEvent` has an event with its own reason: an exit, or a kill. This proof fails if a
record that ends as `Termination.replaced` or `Termination.notCovered` ever counts as one of them. -/
theorem TerminalEvent.reason {p t : State} {kp : O.K} {tid : O.Tid} {c : EndCause} (h : TerminalEvent O p t kp tid c) :
    ∃ r, O.Event p t kp tid (.terminal r) ∧
      match c with
      | .exitCall => ∃ code, r = .exited code
      | .seccompKill | .externalKill => ∃ sig core, r = .killed sig core := by
  cases c with
  | exitCall => obtain ⟨code, h⟩ := h; exact ⟨_, h, code, rfl⟩
  | externalKill => obtain ⟨sig, -, h⟩ := h; exact ⟨_, h, _, _, rfl⟩
  | seccompKill =>
    obtain ⟨o, h, hk, hec, hs⟩ := h
    refine ⟨o, h, ?_⟩
    rcases h with ⟨sig, -, e⟩ | h
    · cases e; exact ⟨_, _, rfl⟩
    · rw [if_pos hk, if_pos hec] at h
      unfold OSContract.SvcEvent at h
      rcases hs with hs | hs | ⟨_, hs⟩ <;> rw [hs] at h <;> cases h <;> exact ⟨_, _, rfl⟩

theorem not_terminal_running (k : O.K) (s : State) : ¬ Terminal (CallSt.running k s) := id

theorem terminal_ended {K : Type} (c : EndCause) : Terminal (CallSt.ended (K := K) c) := trivial

end OSWitness.Standard.Call
end
