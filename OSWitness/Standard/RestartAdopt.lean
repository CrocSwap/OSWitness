/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Event
public import OSWitness.Linux.SigReturn
/-!
# C4 restart arm, Doug D2269: what the adoption narrows and widens

`CallOutcome`'s `.restart` arm now continues by the OS's table `signals.restart` (Contract/Event).
`RestartArmPre` is the pre-D2269 arm: either continuation (`rewound`, or `EINTR` in X0) for every
kind.

- `restart_narrows`: when the table gives one of those two continuations at `kind`, the new arm
  admits only outcomes the old arm admitted.
- `linux_restart_in_spine`: Linux's table (`restartUser`) does so for every kind but
  `restartBlock`, so for `restartSys`, `restartNoIntr` and `restartNoHand` the arm NARROWED.
- `restartBlock` WIDENED: with a handler it is `EINTR` (`linux_restartBlock_handler`, old arm).
  With none it is `restart_syscall` (`linux_restartBlock_none`: `rewound` with X8 := 128), which
  the old arm did not admit and `Deploy.WakeRegs` already does.
-/
@[expose] public section
namespace OSWitness.Standard.RestartAdopt
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Linux
set_option autoImplicit false

variable (O : OSContract)

/-- The pre-D2269 `.restart` arm of `CallOutcome`. -/
def RestartArmPre (u : UserSide) (k : O.K) (tid : O.Tid) (ws : List Buffer) (u' : UserSide)
    (o : EventOutcome O.K O.Tid) : Prop :=
  u'.regs = u.regs ∧ MemConfinedRes ws u.mem u'.mem ∧ MapConfinedRes [] u.map u'.map ∧
    (∀ va, ¬ InBuffers ws va → O.space.content k u' va = O.space.content k u va) ∧
    (O.ReturnToUser (rewound u') k tid o ∨
      O.ReturnToUser { u' with regs := (Ret.err O.calls.eintr).regs u'.regs } k tid o)

/-- The pre-D2269 arm's two continuations. -/
def InSpine (u' v : UserSide) : Prop :=
  v = rewound u' ∨ v = { u' with regs := (Ret.err O.calls.eintr).regs u'.regs }

/-- The adopted arm narrows the old one at a kind whose continuations are the old two. -/
theorem restart_narrows {u : UserSide} {k : O.K} {tid : O.Tid} {kind : RestartKind}
    {ws : List Buffer} {u' : UserSide} {o : EventOutcome O.K O.Tid}
    (hc : ∀ h, InSpine O u' (O.signals.restart kind h u'))
    (hd : O.CallOutcome u k tid (.restart kind ws u') o) :
    RestartArmPre O u k tid ws u' o := by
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

/-- Linux's table gives one of the old two continuations for every kind but `restartBlock`,
when the contract's interrupted-call errno is `EINTR`. -/
theorem linux_restart_in_spine (he : O.calls.eintr = EINTR) (kind : RestartKind)
    (hk : kind ≠ .restartBlock) (h : Option Disposition) (u' : UserSide) :
    InSpine O u' (restartUser kind h u') := by
  have ei : eintrUser u' = { u' with regs := (Ret.err O.calls.eintr).regs u'.regs } := by
    have hg : (fun j => if j.val = 0 then -(BitVec.ofNat 64 EINTR) else u'.regs.gpr j) =
        (fun j => if j = 0 then (Ret.err EINTR).x0 else u'.regs.gpr j) := by
      funext j
      split <;> split
      · rfl
      · rename_i h1 h2; exact absurd (Fin.ext h1) h2
      · rename_i h1 h2; exact absurd (congrArg Fin.val h2) h1
      · rfl
    dsimp only [eintrUser, Ret.regs]
    rw [he, hg]
  have rw' : svcRewound u' = rewound u' := rfl
  cases h with
  | none => cases kind <;> first | exact absurd rfl hk | exact .inl rw'
  | some d =>
    cases kind with
    | restartBlock => exact absurd rfl hk
    | restartNoHand => exact .inr ei
    | restartNoIntr => exact .inl rw'
    | restartSys =>
      show InSpine O u' (if restartUser.hasRestart d then _ else _)
      split
      · exact .inl rw'
      · exact .inr ei

/-- `restartBlock` with a handler: `EINTR`, in the old arm. -/
theorem linux_restartBlock_handler (he : O.calls.eintr = EINTR) (d : Disposition)
    (u' : UserSide) : InSpine O u' (restartUser .restartBlock (some d) u') := by
  have := linux_restart_in_spine O he .restartSys (by intro h; cases h) (some { d with flags := 0#64 }) u'
  simpa [restartUser, restartUser.hasRestart] using this

/-- `restartBlock` with no handler: `restart_syscall`, the call re-issued as number 128 (the
widening; `Deploy.WakeRegs`' fourth form). -/
theorem linux_restartBlock_none (u' : UserSide) :
    (restartUser .restartBlock none u').regs =
      { (rewound u').regs with
        gpr := fun j => if j.val = 8 then 128#64 else u'.regs.gpr j } := rfl

/-- The Linux contract's restart table is `restartUser`. -/
theorem linuxSignals_restart (vdso : VA) : (linuxSignals vdso).restart = restartUser := rfl

end OSWitness.Standard.RestartAdopt
end
