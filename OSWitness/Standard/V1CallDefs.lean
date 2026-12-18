/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.StatementsDefs

@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract)

/-- The call's view kept from `(k, u)` to `(k', u')` on the footprint `F`: the registers, the
regions, and the content at every address of `F`. (`F` excludes what the kernel may write at a
boundary, e.g. the rseq kernel fields.) -/
def ViewKept (F : VA → Prop) (k : O.K) (u : UserSide) (k' : O.K) (u' : UserSide) : Prop :=
  u'.regs = u.regs ∧ (∀ va, O.space.region k' va = O.space.region k va) ∧
    (∀ va, F va → O.space.content k' u' va = O.space.content k u va)

/-- How a quiet event of thread `tid` from `(k, u)` ends: a termination, a block in a quiet kernel
state (`tid`'s registers saved), or a resume of `tid` with the view kept on `F`, again quiet. -/
def QuietOutcome (tid : O.Tid) (F : VA → Prop) (Quiet : O.K → UserSide → Prop) (k : O.K)
    (u : UserSide) (o : EventOutcome O.K O.Tid) : Prop :=
  (∃ e, o = .terminal e) ∨ (∃ k', o = .block k' ∧ Quiet k' u) ∨
    (∃ t k', o = .resume t tid k' ∧ ViewKept O F k u k' (userSide t) ∧ Quiet k' (userSide t))

/-- The laws a `Quiet` predicate on kernel states and user sides meets for thread `tid` and the
footprint `F`. -/
structure QuietLaws (tid : O.Tid) (F : VA → Prop) (Quiet : O.K → UserSide → Prop) : Prop where
  /-- A forced delivery, or one of a deliverable signal, terminates or resumes `tid` with the view
  kept, quiet. -/
  deliver : ∀ k u sig forced o, Quiet k u → (forced = true ∨ O.Deliverable k tid sig) →
    O.Deliver u k tid sig forced o →
    (∃ e, o = .terminal e) ∨
      (∃ t k', o = .resume t tid k' ∧ ViewKept O F k u k' (userSide t) ∧ Quiet k' (userSide t))
  /-- A silent fault keeps the view, quiet. -/
  silent : ∀ k u u' k', Quiet k u → O.faults.silent u k tid u' k' →
    ViewKept O F k u k' u' ∧ Quiet k' u'
  /-- `tid` is the only thread. -/
  noPeer : ∀ k u regs tid', Quiet k u →
    tid' ∈ O.threads.threads (O.threads.save k tid regs) → tid' = tid
  /-- Saving `tid`'s registers keeps it quiet. -/
  save : ∀ k u, Quiet k u → Quiet (O.threads.save k tid u.regs) u
  /-- A resolved fault (registers, regions and all content kept) keeps it quiet. -/
  resolve : ∀ ent k u k' u', Quiet k u → O.faults.resolve ent k tid k' → u'.regs = u.regs →
    (∀ va, O.space.region k' va = O.space.region k va) →
    (∀ va, O.space.content k' u' va = O.space.content k u va) → Quiet k' u'

/-- How an event of a quiet thread ends, allowing the blocked user side to be any `u'` that the
event's silent or resolved update produced (registers kept). -/
def QuietOutcome' (tid : O.Tid) (F : VA → Prop) (Quiet : O.K → UserSide → Prop) (k : O.K)
    (u : UserSide) (o : EventOutcome O.K O.Tid) : Prop :=
  (∃ e, o = .terminal e) ∨ (∃ k' u', o = .block k' ∧ u'.regs = u.regs ∧ Quiet k' u') ∨
    (∃ t k', o = .resume t tid k' ∧ ViewKept O F k u k' (userSide t) ∧ Quiet k' (userSide t))

end OSWitness.Standard
end
