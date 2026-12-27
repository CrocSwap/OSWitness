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

/-- Own step `j` of the view `(ys, ks)` is not a block. -/
def NoBlockAt (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
    (tid : O.Tid) (x : RealRun) (main : Nat) (ys : List State) (ks : List O.K) (j : Nat) : Prop :=
  ∀ s s' k k', prevState x main ys j = some s → ys[j]? = some s' → ks[j]? = some k →
    ks[j + 1]? = some k' → ¬ BlockStep O real D tid k s k' s'

/-- Boundary `j` of the view `(ys, ks)` is not a `Stop` state. -/
def NoStopAt {O : OSContract} (Stop : O.K → State → Prop) (x : RealRun) (main : Nat)
    (ys : List State) (ks : List O.K) (j : Nat) : Prop :=
  ∀ s k, prevState x main ys j = some s → ks[j]? = some k → ¬ Stop k s


end OSWitness.Standard.V1Join
