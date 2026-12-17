/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
/-!
# C4 drafts for Doug (boss 070535; NOT trusted, NOT spine)

C4 statements that would add trust if adopted, so they wait for Doug (D-OVERNIGHT-1217). This
file only states them and checks they type-check against the current spine.

## (a) Restart vs `EINTR`: ADOPTED (Doug D2269)

Promoted into the spine: `SignalSpec.restart`, `OSContract.HandlerNext` and the `.restart` arm of
`CallOutcome` (Contract/Event.lean). The comparison with the pre-D2269 arm is
`Standard/V1RestartAdopt.lean`.

## (d) N1 for call writes to sync words (C4-OBLIGATION-MAP.md, OPEN)

`KernelStep` is one atomic step for a whole call, and `SyncOfWords` gives aligned 4-byte sync
words. Nothing says the call changes at most one sync word in that step. A multi-threaded
premise needs that: a peer's futex word must not change together with another word in one
indivisible step that hardware could not produce. `CallSyncOneWord` states it per step. Linux
`writesOf` is `allMemory`, so the law has to be on the step's changed bytes, not on the declared
writes. Expected to hold for the futex rows: `WAKE_OP` and the PI ops write only `uaddr2`
(`futex_atomic_op_inuser`, `futex_lock_pi_atomic`). Out of its reach: the undeclared exit writes
(`clear_child_tid`, robust list; ledger F8 REJECT), which are not in any call's `syncOf`.
Before adoption it needs a Linux proof and a non-vacuity witness with a real changed sync word
(D2023).
-/
@[expose] public section
namespace OSWitness.Drafts.C4
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
set_option autoImplicit false

variable (O : OSContract)

variable (real : Type) [SailReal real]

/-- Draft (d): an SVC step changes at most one aligned 4-byte word of the call's sync words. A
conjunct to add to `KernelStep` for a multi-threaded premise. -/
def CallSyncOneWord (st : RunStep) : Prop :=
  ∀ t, EntryStep real st.pre t → (entryOf st.pre t).ec = 0x15#6 →
    ∃ w, ∀ p, Changed st p →
      BufPA st.pre (O.calls.syncOf (callNr (userSide t)) (callArgs (userSide t))) p → p / 4 = w

end OSWitness.Drafts.C4
end
