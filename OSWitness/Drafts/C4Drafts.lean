/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
public import OSWitness.Linux.Restart
/-!
# C4 drafts for Doug (boss 070535; NOT trusted, NOT spine)

Two C4 statements that would add trust if adopted, so they wait for Doug (D-OVERNIGHT-1217). This
file only states them and checks they type-check against the current spine.

## (a) Restart vs `EINTR` (spine TODO(C4), Contract/Event.lean:120)

Today `CallOutcome`'s `.restart` arm lets the OS pick either continuation for every `RestartKind`.
`RestartOutcomeD cont` fixes it. If no signal is about to be delivered to a handler, the call
continues from `cont kind none u'` (`ReturnToUser`: it may still be switched out). Otherwise the
handler's signal `sig` is delivered from `cont kind (some (action sig)) u'`. `cont` is the OS's
table; Linux's is `restartUser` (Linux/Restart.lean, arch/arm64/kernel/signal.c:1626-1686).

`restartOutcomeD_narrows`: when every continuation `cont` gives is one of the current spine's
two (`rewound`, or `EINTR` in X0), the draft admits only outcomes the current arm admits.
`linux_restart_in_spine` checks that Linux's table meets that hypothesis for every kind except
`restartBlock`. So adopting (a) with Linux's `restartUser` NARROWS the arm for `restartSys`,
`restartNoIntr` and `restartNoHand` (consumers gain a fact they would have to trust) and WIDENS it
for `restartBlock` (it adds the `restart_syscall` continuation, needed for faithfulness; burn-3
071950). Both directions are spine changes: Doug's call.

Finding for Doug: with no handler, `restartBlock` (`-ERESTART_RESTARTBLOCK`) restarts as
`restart_syscall` (X8 := 128, `restartBlock_sets_x8`), which the current `.restart` arm does
NOT admit: it allows only `rewound` and `EINTR`. No Linux row returns `.restart .restartBlock`
today (Clone, Madvise: `restartNoIntr`; Wait: `restartSys`), so the gap is latent. It becomes
live with any timed futex or nanosleep row. `WakeStep`'s `WakeRegs` already has the X8 = 128
case. A default-kill signal with no handler is `¬ HandlerNext`, so the call continues by
`ReturnToUser (cont kind none u')`, whose `ReturnAs` still delivers the kill, as in Linux.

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

/-- A signal is about to be delivered to an installed handler (not `SIG_DFL`, not `SIG_IGN`). -/
def HandlerNext (k : O.K) (tid : O.Tid) (sig : Signal) : Prop :=
  O.Deliverable k tid sig ∧ ¬ O.DefaultApplies k tid sig false ∧
    (O.signals.action k sig).handler ≠ 1

/-- Draft (a): the `.restart` arm with the continuation fixed by `kind` and the handler. The
first four conjuncts are the current arm's frame, unchanged. -/
def RestartOutcomeD (cont : RestartKind → Option Disposition → UserSide → UserSide)
    (u : UserSide) (k : O.K) (tid : O.Tid) (kind : RestartKind) (ws : List Buffer)
    (u' : UserSide) (o : EventOutcome O.K O.Tid) : Prop :=
  u'.regs = u.regs ∧ MemConfinedRes ws u.mem u'.mem ∧ MapConfinedRes [] u.map u'.map ∧
    (∀ va, ¬ InBuffers ws va → O.space.content k u' va = O.space.content k u va) ∧
    (((∀ sig, ¬ HandlerNext O k tid sig) ∧ O.ReturnToUser (cont kind none u') k tid o) ∨
      ∃ sig, HandlerNext O k tid sig ∧
        O.Deliver (cont kind (some (O.signals.action k sig)) u') k tid sig false o)

/-- The current spine's two continuations. -/
def InSpine (u' v : UserSide) : Prop :=
  v = rewound u' ∨ v = { u' with regs := (Ret.err O.calls.eintr).regs u'.regs }

/-- Draft (a) narrows the current `.restart` arm, for a table whose continuations are the
current two. -/
theorem restartOutcomeD_narrows (cont : RestartKind → Option Disposition → UserSide → UserSide)
    {u : UserSide} {k : O.K} {tid : O.Tid} {kind : RestartKind} {ws : List Buffer}
    {u' : UserSide} {o : EventOutcome O.K O.Tid}
    (hc : ∀ h, InSpine O u' (cont kind h u')) (hd : RestartOutcomeD O cont u k tid kind ws u' o) :
    O.CallOutcome u k tid (.restart kind ws u') o := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  refine ⟨h1, h2, h3, h4, ?_⟩
  have ret : ∀ v, InSpine O u' v → O.ReturnToUser v k tid o →
      O.ReturnToUser (rewound u') k tid o ∨
        O.ReturnToUser { u' with regs := (Ret.err O.calls.eintr).regs u'.regs } k tid o := by
    rintro v (rfl | rfl) h
    · exact .inl h
    · exact .inr h
  rcases h5 with ⟨-, h⟩ | ⟨sig, ⟨hdel, -, -⟩, h⟩
  · exact ret _ (hc none) h
  · exact ret _ (hc _) (.inl (.inr ⟨sig, hdel, h⟩))

/-- Linux's table (`restartUser`) gives one of the current two continuations for every kind but
`restartBlock`, when the contract's interrupted-call errno is `EINTR`. -/
theorem linux_restart_in_spine (he : O.calls.eintr = Linux.EINTR) (kind : RestartKind)
    (hk : kind ≠ .restartBlock) (h : Option Disposition) (u' : UserSide) :
    InSpine O u' (Linux.restartUser kind h u') := by
  have ei : Linux.eintrUser u' = { u' with regs := (Ret.err O.calls.eintr).regs u'.regs } := by
    have hg : (fun j => if j.val = 0 then -(BitVec.ofNat 64 Linux.EINTR) else u'.regs.gpr j) =
        (fun j => if j = 0 then (Ret.err Linux.EINTR).x0 else u'.regs.gpr j) := by
      funext j
      split <;> split
      · rfl
      · rename_i h1 h2; exact absurd (Fin.ext h1) h2
      · rename_i h1 h2; exact absurd (congrArg Fin.val h2) h1
      · rfl
    dsimp only [Linux.eintrUser, Ret.regs]
    rw [he, hg]
  have rw' : Linux.svcRewound u' = rewound u' := rfl
  cases h with
  | none => cases kind <;> first | exact absurd rfl hk | exact .inl rw'
  | some d =>
    cases kind with
    | restartBlock => exact absurd rfl hk
    | restartNoHand => exact .inr ei
    | restartNoIntr => exact .inl rw'
    | restartSys =>
      show InSpine O u' (if Linux.restartUser.hasRestart d then _ else _)
      split
      · exact .inl rw'
      · exact .inr ei

variable (real : Type) [SailReal real]

/-- Draft (d): an SVC step changes at most one aligned 4-byte word of the call's sync words. A
conjunct to add to `KernelStep` for a multi-threaded premise. -/
def CallSyncOneWord (st : RunStep) : Prop :=
  ∀ t, EntryStep real st.pre t → (entryOf st.pre t).ec = 0x15#6 →
    ∃ w, ∀ p, Changed st p →
      BufPA st.pre (O.calls.syncOf (callNr (userSide t)) (callArgs (userSide t))) p → p / 4 = w

end OSWitness.Drafts.C4
end
