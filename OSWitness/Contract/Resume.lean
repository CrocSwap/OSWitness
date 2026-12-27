/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Laws
/-!
# Resumes carry the resume invariant (R1, D1654)

Every `.resume r tid' k'` outcome of an event is admitted at one of two sites: `ReturnAs` (Event.lean)
or the delivery step of `DeliverCore`. Both require `O.resumeInv r k' tid'`. So `ResumesNamed`
holds for every contract (`OSContract.resumesNamed_holds`).

Before D1654, both sites admitted any state with the right `userSide`. The PAC key registers are
outside the user view, so `ResumesNamed` together with `ResumeKeys` could not hold once a resume was
reachable (R1, sve-v; the test is `Drafts/R1OldShape.lean`).
-/
@[expose] public section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract} {r : State} {tid' : O.Tid} {k' : O.K}

theorem deliverCore_resume {u : UserSide} {k : O.K} {tid : O.Tid} {sig : Signal} {forced : Bool}
    (h : O.DeliverCore u k tid sig forced (.resume r tid' k')) : O.resumeInv r k' tid' := by
  rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, t, k'', _, hi, h⟩
  · cases h
  · cases h
  · cases h; exact hi

theorem deliver_resume {u : UserSide} {k : O.K} {tid : O.Tid} {sig : Signal} {forced : Bool}
    (h : O.Deliver u k tid sig forced (.resume r tid' k')) : O.resumeInv r k' tid' := by
  generalize ho : EventOutcome.resume r tid' k' = o at h
  induction h with
  | one h => subst ho; rcases h with ⟨_, _, _, _, _, h⟩ | ⟨_, h⟩ <;> exact deliverCore_resume h
  | more _ _ _ ih => exact ih ho

theorem returnAs_resume {u : UserSide} {k : O.K} {tid : O.Tid}
    (h : O.ReturnAs u k tid (.resume r tid' k')) : O.resumeInv r k' tid' := by
  rcases h with ⟨_, t, _, hi, h⟩ | ⟨_, _, h⟩
  · cases h; exact hi
  · exact deliver_resume h

theorem switchFrom_resume {u : UserSide} {k : O.K} {tid : O.Tid}
    (h : O.SwitchFrom u k tid (.resume r tid' k')) : O.resumeInv r k' tid' := by
  rcases h with h | ⟨_, _, _, _, _, h⟩
  · cases h
  · exact returnAs_resume h

theorem returnToUser_resume {u : UserSide} {k : O.K} {tid : O.Tid}
    (h : O.ReturnToUser u k tid (.resume r tid' k')) : O.resumeInv r k' tid' := by
  rcases h with h | h
  · exact returnAs_resume h
  · exact switchFrom_resume h

theorem callOutcome_resume {u : UserSide} {k : O.K} {tid : O.Tid} {res : CallResult O.K}
    (h : O.CallOutcome u k tid res (.resume r tid' k')) : O.resumeInv r k' tid' := by
  cases res with
  | done e u' => obtain ⟨_, _, _, h⟩ := h; exact returnToUser_resume h
  | block key => exact switchFrom_resume h
  | restart _ ws u' =>
    obtain ⟨_, _, _, _, ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩⟩ := h
    · exact returnToUser_resume h
    · exact deliver_resume h
    · cases h
  | terminal t => cases h

theorem sigreturnEvent_resume {u : UserSide} {k : O.K} {tid : O.Tid}
    (h : O.SigreturnEvent u k tid (.resume r tid' k')) : O.resumeInv r k' tid' := by
  rcases h with ⟨_, _, _, h⟩ | ⟨_, h⟩
  · exact returnToUser_resume h
  · exact deliver_resume h

theorem svcEvent_resume {u : UserSide} {k : O.K} {tid : O.Tid}
    (h : O.SvcEvent u k tid (.resume r tid' k')) : O.resumeInv r k' tid' := by
  unfold OSContract.SvcEvent at h
  split at h
  · split at h
    · exact sigreturnEvent_resume h
    · split at h
      · obtain ⟨_, _, h⟩ := h; exact callOutcome_resume h
      · obtain ⟨_, h⟩ := h; exact callOutcome_resume h
  · split at h
    · exact sigreturnEvent_resume h
    · split at h
      · obtain ⟨_, _, h⟩ := h; exact callOutcome_resume h
      · obtain ⟨_, h⟩ := h; exact callOutcome_resume h
  · obtain ⟨_, h⟩ := h; exact callOutcome_resume h
  · cases h
  · cases h
  · cases h
  · exact deliver_resume h

theorem faultEvent_resume {ent : Entry} {u : UserSide} {k : O.K} {tid : O.Tid}
    (h : O.FaultEvent ent u k tid (.resume r tid' k')) : O.resumeInv r k' tid' := by
  obtain ⟨cls, _, h⟩ := h
  cases cls with
  | resolved => obtain ⟨_, _, _, _, _, _, h⟩ := h; exact returnToUser_resume h
  | emulated => obtain ⟨_, _, h⟩ := h; exact returnToUser_resume h
  | unresolved sig => exact deliver_resume h
  | silent => obtain ⟨_, _, _, h⟩ := h; exact returnToUser_resume h

theorem asyncEvent_resume {ent : Entry} {u : UserSide} {k : O.K} {tid : O.Tid}
    (h : O.AsyncEvent ent u k tid (.resume r tid' k')) : O.resumeInv r k' tid' := by
  obtain ⟨cls, _, h⟩ := h
  cases cls with
  | resolved => exact h.elim
  | emulated => exact h.elim
  | unresolved sig => exact deliver_resume h
  | silent => obtain ⟨_, _, _, h⟩ := h; exact returnToUser_resume h

theorem event_resume {s t : State} {k : O.K} {tid : O.Tid}
    (ev : O.Event s t k tid (.resume r tid' k')) : O.resumeInv r k' tid' := by
  rcases ev with ⟨_, _, h⟩ | ev
  · cases h
  · split at ev
    · split at ev
      · exact svcEvent_resume ev
      · exact faultEvent_resume ev
    · exact asyncEvent_resume ev

/-- R1 (D1654): `ResumesNamed` holds for every contract. -/
theorem OSContract.resumesNamed_holds (O : OSContract) : O.ResumesNamed :=
  fun _ _ _ _ _ _ _ ev => event_resume ev

end OSWitness.Contract
end
