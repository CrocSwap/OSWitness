/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1Call
/-!
# The M1b' join, generic part (Phase C J5'; D1746)

`steps_inv`: an invariant `J` of `(kernel state, model state)` that the three kinds of own step
keep (environment steps; an EL0 Sail cycle; a kernel event that resumes the thread) holds at every
own-step boundary of a `SeqViewV1`'s own steps reached before the first block. Generic in the
contract, the deployment, the thread and `J`.

`resume_quiet`: the event branch for a quiet thread. A non-SVC, non-emulated kernel event that
resumes the thread resumes it with the entry user side's view kept on `F` and again `Quiet`
(J2's `event_quiet`, both `AsyncEvent` arms included). It is generic in `QuietLaws`, so
`linuxQuietLawsR` (option B) or `linuxQuietLaws` (option A) plugs in.

Scope (boss D1746 decision (b3); wording per reviewer-2). Guaranteed up to the thread's first kernel
entry; past it, only while the view presents each entry as a resume event. (A `BlockStep` needs an
`EntryStep`, so the floor is the first kernel entry; a `Stop` predicate also ends the claim, e.g. at
an EL ≠ 0 state reached by an own step's plain cycle arm, which has no EL0 condition.) It must not
be read as "the card's result holds". Reason for stopping at a block: after an own step ends in
`.block k'`, the next own step starts at the entry state, at EL ≠ 0. `EntryStep` needs EL0
(`Machine/Boundary.lean`), so the only own step from there is a raw Sail cycle, which the contract
does not constrain. (b1), a fourth `OwnStep` arm "wake" in `Standard/Statements.lean`, is the spine
change (Doug) that would carry the claim across a block. The theorems here stay generic, so it plugs
in.

Preemption (reviewer-2's question). An `Event` is the kernel's whole handling from the entry to the
return. `.resume` places no bound on what happens in between, and other processes are not threads of
the contract's `K`. So "IRQ, the kernel runs something else, later resumes this thread" can be ONE
resume event (J2 keeps the view across it). But the contract's `SwitchFrom` always allows `.block`
(the kernel idles) after a silent IRQ, and the view is the one `SeqViewSound` provides
(existential). So which of the two a given preemption appears as is not fixed by the statements. The
claim covers it when the view shows a resume, and stops at it when the view shows a block.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1Join
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract} {real : Type} [SailReal real] {D : DeploymentConstraints O}
  {tid : O.Tid}

/-- The block arm of an own step: environment steps, then a kernel event that blocks the thread,
`s'` the entry state. -/
def BlockStep (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tid : O.Tid) (k : O.K) (s : State) (k' : O.K) (s' : State) : Prop :=
  ∃ kp p t, EnvChain O D tid k s kp p ∧ EntryStep real p t ∧ O.Event p t kp tid (.block k') ∧
    s' = t

/-- One own step from a `J` state ends in `J` or `Stop`, or it is a block. -/
theorem ownStep_inv (J Stop : O.K → State → Prop)
    (hEnv : ∀ {k s k' p}, J k s → EnvChain O D tid k s k' p → J k' p)
    (hCyc : ∀ {k p s'}, J k p → SailCycleV42 real p s' → J k s' ∨ Stop k s')
    (hRes : ∀ {k p t s' k'}, J k p → EntryStep real p t → O.Event p t k tid (.resume s' tid k') →
      J k' s' ∨ Stop k' s')
    {k k' : O.K} {s s' : State} (hJ : J k s) (h : OwnStep O real D tid k s k' s') :
    (J k' s' ∨ Stop k' s') ∨ BlockStep O real D tid k s k' s' := by
  obtain ⟨kp, p, henv, hcyc | ⟨t, he, hev⟩ | ⟨t, he, hev, hst⟩⟩ := h
  · exact .inl (hcyc.2 ▸ hCyc (hEnv hJ henv) hcyc.1)
  · exact .inl (hRes (hEnv hJ henv) he hev)
  · exact .inr ⟨kp, p, t, henv, he, hev, hst⟩

/-- Own step `j` of the view `(ys, ks)` is not a block. -/
def NoBlockAt (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tid : O.Tid) (x : RealRun) (main : Nat) (ys : List State) (ks : List O.K) (j : Nat) : Prop :=
  ∀ s s' k k', prevState x main ys j = some s → ys[j]? = some s' → ks[j]? = some k →
    ks[j + 1]? = some k' → ¬ BlockStep O real D tid k s k' s'

/-- Boundary `j` of the view `(ys, ks)` is not a `Stop` state. -/
def NoStopAt {O : OSContract} (Stop : O.K → State → Prop) (x : RealRun) (main : Nat)
    (ys : List State) (ks : List O.K) (j : Nat) : Prop :=
  ∀ s k, prevState x main ys j = some s → ks[j]? = some k → ¬ Stop k s

/-- **J5', generic.** `J` at the start, kept by every own-step kind until a `Stop` state, holds or
has stopped at every own-step boundary `i` reached before the first block and the first stop.
(`Stop := fun _ _ => False` gives the plain invariant.) -/
theorem steps_inv (J Stop : O.K → State → Prop)
    (hEnv : ∀ {k s k' p}, J k s → EnvChain O D tid k s k' p → J k' p)
    (hCyc : ∀ {k p s'}, J k p → SailCycleV42 real p s' → J k s' ∨ Stop k s')
    (hRes : ∀ {k p t s' k'}, J k p → EntryStep real p t → O.Event p t k tid (.resume s' tid k') →
      J k' s' ∨ Stop k' s')
    {x : RealRun} {main : Nat} {ys : List State} {ks : List O.K}
    (hlen : ks.length = ys.length + 1)
    (hstep : ∀ i s s' k k', prevState x main ys i = some s → ys[i]? = some s' →
      ks[i]? = some k → ks[i + 1]? = some k' → OwnStep O real D tid k s k' s')
    (hs0 : ∃ s, prevState x main ys 0 = some s)
    (h0 : ∀ s k, prevState x main ys 0 = some s → ks[0]? = some k → J k s ∨ Stop k s) :
    ∀ i, i ≤ ys.length → (∀ j, j < i → NoBlockAt O real D tid x main ys ks j) →
      (∀ j, j < i → NoStopAt Stop x main ys ks j) →
      ∀ s k, prevState x main ys i = some s → ks[i]? = some k → J k s ∨ Stop k s := by
  intro i
  induction i with
  | zero => intro _ _ _ s k hs hk; exact h0 s k hs hk
  | succ i ih =>
    intro hi hnb hns s' k' hs' hk'
    have hy : ys[i]? = some s' := hs'
    obtain ⟨s, hs⟩ : ∃ s, prevState x main ys i = some s := by
      cases i with
      | zero => exact hs0
      | succ j => exact ⟨ys[j], by simp [prevState]⟩
    obtain ⟨k, hk⟩ : ∃ k, ks[i]? = some k := ⟨ks[i], by simp⟩
    have hJS := ih (by omega) (fun j hj => hnb j (by omega)) (fun j hj => hns j (by omega))
      s k hs hk
    have hJ : J k s := hJS.resolve_right (hns i (by omega) s k hs hk)
    rcases ownStep_inv J Stop hEnv hCyc hRes hJ (hstep i s s' k k' hs hy hk hk') with h | h
    · exact h
    · exact absurd h (hnb i (by omega) s s' k k' hs hy hk hk')

/-- **J2 at a resume.** For a quiet thread, a non-SVC, non-emulated kernel event that resumes it
keeps the entry user side's view on `F` and is quiet again. -/
theorem resume_quiet {F : VA → Prop} {Quiet : O.K → UserSide → Prop}
    (L : QuietLaws O tid F Quiet) {p t s' : State} {k k' : O.K} (hq : Quiet k (userSide t))
    (hsvc : (entryOf p t).kind = .sync → (entryOf p t).ec ≠ 0x15#6)
    (hemu : ¬ O.faults.classify (entryOf p t) k tid .emulated)
    (h : O.Event p t k tid (.resume s' tid k')) :
    ViewKept O F k (userSide t) k' (userSide s') ∧ Quiet k' (userSide s') := by
  rcases event_quiet L hq hsvc hemu h with ⟨e, he⟩ | ⟨k₁, u₁, he, -⟩ | ⟨t₁, k₁, he, hv, hq₁⟩
  · cases he
  · cases he
  · cases he; exact ⟨hv, hq₁⟩

/-- **J5', on a sequential view.** If `J` (or `Stop`) holds at the launch state and the run's
start, and every own-step kind keeps `J` until a `Stop` state, then a v1 view has `J` or `Stop` at
every own-step boundary before the first block and the first stop. -/
theorem seqView_inv {tidOf : Nat → O.Tid} {main : Nat} {x : RealRun}
    (J Stop : O.K → State → Prop)
    (hEnv : ∀ {k s k' p}, J k s → EnvChain O D (tidOf main) k s k' p → J k' p)
    (hCyc : ∀ {k p s'}, J k p → SailCycleV42 real p s' → J k s' ∨ Stop k s')
    (hRes : ∀ {k p t s' k'}, J k p → EntryStep real p t →
      O.Event p t k (tidOf main) (.resume s' (tidOf main) k') → J k' s' ∨ Stop k' s')
    (hst : (x.start main).isSome)
    (h0 : ∀ k0 s, LaunchK O tidOf main x k0 → prevState x main [] 0 = some s →
      J k0 s ∨ Stop k0 s)
    (hv : SeqViewV1 O real D tidOf main x) :
    ∃ (k0 : O.K) (ys : List State) (ks : List O.K),
      LaunchK O tidOf main x k0 ∧ ys.map userSide = (x.states main).map userSide ∧
      ks.length = ys.length + 1 ∧ ks[0]? = some k0 ∧
      ∀ i, i ≤ ys.length → (∀ j, j < i → NoBlockAt O real D (tidOf main) x main ys ks j) →
        (∀ j, j < i → NoStopAt Stop x main ys ks j) →
        ∀ s k, prevState x main ys i = some s → ks[i]? = some k → J k s ∨ Stop k s := by
  obtain ⟨k0, ys, ks, hL, hys, hlen, hk0, hstep, -⟩ := hv
  refine ⟨k0, ys, ks, hL, hys, hlen, hk0, steps_inv J Stop hEnv hCyc hRes hlen hstep ?_ ?_⟩
  · cases h : x.start main with
    | none => rw [h] at hst; cases hst
    | some s0 => exact ⟨{ s0 with mem := x.init }, by simp [prevState, h]⟩
  · intro s k hs hk
    rw [hk0] at hk; cases hk
    exact h0 k0 s hL hs

end OSWitness.Standard.V1Join
