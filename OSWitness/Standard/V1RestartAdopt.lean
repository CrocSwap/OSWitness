/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Event
public import OSWitness.Linux.SigReturn
public import OSWitness.Linux.OS
public import OSWitness.Standard.V1CallLinux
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
    (∀ va, ¬ InBuffersT ws va → O.space.content k u' va = O.space.content k u va) ∧
    (O.ReturnToUser (rewound u') k tid o ∨
      O.ReturnToUser { u' with regs := (Ret.err O.calls.eintr).regs u'.regs } k tid o)

/-- The pre-D2269 arm's two continuations. -/
def InSpine (u' v : UserSide) : Prop :=
  v = rewound u' ∨ v = { u' with regs := (Ret.err O.calls.eintr).regs u'.regs }

/-- A deliverable signal whose default action kills gives the kill from any user side, through
`ReturnAs` (the old arm's route to it). -/
theorem kill_returnToUser {k : O.K} {tid : O.Tid} {o : EventOutcome O.K O.Tid} {sig : Signal}
    (hd : O.Deliverable k tid sig) (hk : O.DefaultKills k tid sig false)
    (ho : o = .terminal (O.killedBy sig)) (v : UserSide) : O.ReturnToUser v k tid o :=
  .inl (.inr ⟨sig, hd, .inr ⟨fun hf => hf.2.1 hk, .inl ⟨hk, ho⟩⟩⟩)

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
  rcases h5 with ⟨-, h⟩ | ⟨sig, ⟨hdel, -, -⟩, h⟩ | ⟨sig, hd, hk, ho⟩
  · exact ret _ (hc none) h
  · exact ret _ (hc _) (.inl (.inr ⟨sig, hdel, h⟩))
  · exact .inl (kill_returnToUser O hd hk ho _)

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
  have := linux_restart_in_spine O he .restartSys (by intro h; cases h)
    (some { d with flags := 0#64 }) u'
  simpa [restartUser, restartUser.hasRestart] using this

/-- `restartBlock` with no handler: `restart_syscall`, the call re-issued as number 128 (the
widening; `Deploy.WakeRegs`' fourth form). -/
theorem linux_restartBlock_none (u' : UserSide) :
    (restartUser .restartBlock none u').regs =
      { (rewound u').regs with
        gpr := fun j => if j.val = 8 then 128#64 else u'.regs.gpr j } := rfl

/-- The Linux contract's restart table is `restartUser`. -/
theorem linuxSignals_restart (vdso : VA) : (linuxSignals vdso).restart = restartUser := rfl

/-! ## All kinds against the adopted arm (burn-3 D2269 checklist 1-2) -/

/-- `restart_syscall` (arch/arm64/kernel/signal.c:1654-1656 `regs[0] = orig_x0`,
`pc = restart_addr`; :1688-1690 `setup_restart_syscall` with no handler delivered; :1582
`regs[8] = __NR_restart_syscall`; include/uapi/asm-generic/unistd.h:358 `__NR_restart_syscall 128`):
the call rewound, with X8 := 128. -/
def restartSyscall (u' : UserSide) : UserSide :=
  { u' with regs := { (rewound u').regs with
      gpr := fun j => if j.val = 8 then 128#64 else u'.regs.gpr j } }

/-- The adopted arm's continuations for Linux: the old two, or `restart_syscall`. -/
def InSpineD2269 (u' v : UserSide) : Prop := InSpine O u' v ∨ v = restartSyscall u'

/-- Linux's table, every kind and handler, lies in `InSpineD2269`. -/
theorem linux_restart_all (he : O.calls.eintr = EINTR) (kind : RestartKind)
    (h : Option Disposition) (u' : UserSide) :
    InSpineD2269 O u' (restartUser kind h u') := by
  by_cases hk : kind = .restartBlock
  · subst hk
    cases h with
    | none => exact .inr rfl
    | some d => exact .inl (linux_restartBlock_handler O he d u')
  · exact .inl (linux_restart_in_spine O he kind hk h u')

/-- The restarted call of `restart_syscall` is number 128 (`callNr` is X8 mod 2^32, D2191). -/
theorem linux_restartBlock_callNr (u' : UserSide) :
    callNr (restartUser .restartBlock none u') = 128 := by
  show (BitVec.ofNat 64 nrRestartSyscall).toNat % 2 ^ 32 = 128
  decide

/-- **Narrows** (Linux): for every kind but `restartBlock`, the adopted arm implies the old arm. -/
theorem linux_restart_narrows (hr : O.signals.restart = restartUser) (he : O.calls.eintr = EINTR)
    {u : UserSide} {k : O.K} {tid : O.Tid} {kind : RestartKind} {ws : List Buffer}
    {u' : UserSide} {o : EventOutcome O.K O.Tid} (hk : kind ≠ .restartBlock)
    (hd : O.CallOutcome u k tid (.restart kind ws u') o) : RestartArmPre O u k tid ws u' o :=
  restart_narrows O (fun h => hr ▸ linux_restart_in_spine O he kind hk h u') hd

/-- **Widens** (Linux, `restartBlock`): with no handler about to run, the adopted arm continues
from `restart_syscall`. -/
theorem linux_restartBlock_widens (hr : O.signals.restart = restartUser)
    {u : UserSide} {k : O.K} {tid : O.Tid} {ws : List Buffer}
    {u' : UserSide} {o : EventOutcome O.K O.Tid}
    (hn : ∀ sig, ¬ O.HandlerNext k tid sig)
    (hd : O.CallOutcome u k tid (.restart .restartBlock ws u') o) :
    O.ReturnToUser (restartSyscall u') k tid o := by
  obtain ⟨-, -, -, -, ⟨-, h⟩ | ⟨sig, hs, -⟩ | ⟨sig, hd, hk, ho⟩⟩ := hd
  · rw [hr] at h; exact h
  · exact absurd hs (hn sig)
  · exact kill_returnToUser O hd hk ho _

/-! ## Non-vacuity (D2023; burn-3 checklist 3) -/

/-- A Linux futex `WAIT` interrupted with `-ERESTART_RESTARTBLOCK` and no signal pending: the row
admits `.restart .restartBlock`, and the adopted arm admits the event ending with the thread parked
at the `restart_syscall` registers, X8 = 128. -/
theorem linux_restartBlock_witness (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) :
    ∃ (i : CallInput LinuxK Nat) (o : EventOutcome LinuxK Nat),
      futexRow i (.restart .restartBlock [] i.user) ∧
      (linuxOS vvar vdso fa).CallOutcome i.user i.k i.tid (.restart .restartBlock [] i.user) o ∧
      o = .block (linuxThreads.save i.k i.tid (restartSyscall i.user).regs) ∧
      (restartSyscall i.user).regs.gpr ⟨8, by omega⟩ = 128#64 := by
  let k : LinuxK := v1QuietK 1 0#64
  let u : UserSide := { userSide (default : IsaWitness.Std.State) with
    regs := { (userSide (default : IsaWitness.Std.State)).regs with gpr := fun _ => 0#64 } }
  let i : CallInput LinuxK Nat := ⟨u.regs.gpr ∘ (fun j => ⟨j.val, by omega⟩), u, k, 1⟩
  refine ⟨i, .block (linuxThreads.save k 1 (restartSyscall u).regs), ?_, ?_, rfl, rfl⟩
  · show futexRow i _
    unfold futexRow
    have hd : futexDispatched i.args := by
      unfold futexDispatched futexCmd futexClockRt futexKnown; decide
    have hc : futexCmd i.args = 0 := by unfold futexCmd; decide
    simp only [hd, hc, not_true_eq_false, ↓reduceIte, true_or]
    exact .inr (.inl ⟨_, _, rfl⟩)
  · refine ⟨rfl, fun _ _ => .inl rfl, fun va _ => ?_, fun _ _ => rfl, .inl ⟨?_, ?_⟩⟩
    · cases h : u.map va with
      | none => exact .inl rfl
      | some e => exact .inr (.inr ⟨e, e, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · rintro sig ⟨⟨hp, -⟩, -⟩
      apply hp
      show ((0#64 ||| 0#64) &&& sigBit sig.num) = 0#64
      simp
    · exact .inr (.inl rfl)

set_option maxRecDepth 8000 in
private theorem frame_pos : 0 < (sigStackTop ⟨0#64, 0, 0#32⟩ (v1Action 11) 0x10000#64 -
    frameAt (sigStackTop ⟨0#64, 0, 0#32⟩ (v1Action 11) 0x10000#64)).toNat := by
  decide

/-- The `restartSys` handler branch is inhabited: `SIGSEGV` pending to a handler without
`SA_RESTART`, so the call's continuation is `-EINTR` in X0 (signal.c:1668-1675), and the delivery
from it is attempted. The frame cannot be written (no region), so the attempt ends in the
`frameFailSig` kill (D1596); this exhibits the arm's `Deliver` branch at the `EINTR` user side. -/
theorem linux_restartSys_handler_witness (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) :
    ∃ (u : UserSide) (k : LinuxK) (o : EventOutcome LinuxK Nat),
      (linuxOS vvar vdso fa).CallOutcome u k (1 : Nat) (.restart .restartSys [] u) o ∧
      (∃ sig, (linuxOS vvar vdso fa).HandlerNext k (1 : Nat) sig) ∧
      restartUser .restartSys (some (k.sig.action 11)) u = eintrUser u := by
  let k : LinuxK := { v1QuietK 1 0#64 with
    sig := ⟨v1Action, fun _ => 0#64, fun t => if t = 1 then sigBit 11 else 0#64, 0#64,
      fun _ => ⟨0#64, 0, 0#32⟩⟩ }
  let u : UserSide := { userSide (default : IsaWitness.Std.State) with
    regs := { (userSide (default : IsaWitness.Std.State)).regs with sp := 0x10000#64 } }
  have hn : (linuxOS vvar vdso fa).HandlerNext k (1 : Nat) ⟨11⟩ := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show ((if (1 : Nat) = 1 then sigBit 11 else 0#64) ||| 0#64) &&& sigBit 11 ≠ 0#64
      decide
    · show ¬ ((0#64 &&& sigBit 11) ≠ 0#64)
      decide
    · rintro (h | ⟨h, -⟩)
      · exact (by decide : (v1Action 11).handler ≠ 0#64) h
      · cases h
    · show (v1Action 11).handler ≠ 1#64
      decide
  have hr : restartUser .restartSys (some (k.sig.action 11)) u = eintrUser u := by
    show restartUser .restartSys (some (v1Action 11)) u = eintrUser u
    exact restartSys_eintr _ _ (by decide)
  refine ⟨u, k, .terminal ((linuxOS vvar vdso fa).killedBy ⟨11⟩), ?_, ⟨_, hn⟩, hr⟩
  refine ⟨rfl, fun _ _ => .inl rfl, fun va _ => ?_, fun _ _ => rfl, .inr (.inl ⟨⟨11⟩, hn, ?_⟩)⟩
  · cases h : u.map va with
    | none => exact .inl rfl
    | some e => exact .inr (.inr ⟨e, e, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · rw [show (linuxOS vvar vdso fa).signals.restart .restartSys
        (some ((linuxOS vvar vdso fa).signals.action k ⟨11⟩)) u = eintrUser u from hr]
    have hnk : ¬ (linuxOS vvar vdso fa).DefaultKills k (1 : Nat) ⟨11⟩ false := fun h => hn.2.1 h.1
    refine .inr ⟨fun h => h.1 rfl, .inr (.inl ⟨hnk, ?_, rfl⟩)⟩
    refine ⟨(by decide : (v1Action 11).handler ≠ sigDfl),
      (by decide : (v1Action 11).handler ≠ sigIgn), 0, ?_, ?_⟩
    · show 0 < (sigStackTop ⟨0#64, 0, 0#32⟩ (v1Action 11) 0x10000#64 -
        frameAt (sigStackTop ⟨0#64, 0, 0#32⟩ (v1Action 11) 0x10000#64)).toNat
      exact frame_pos
    · rintro ⟨r, hr', -⟩
      cases hr'

/-- burn-3 MED-1 plant: `SIGINT` (2, `SIG_DFL`, terminate) and `SIGSEGV` (11, a handler) both
pending and unblocked at an `-ERESTARTSYS` return. Linux dequeues `SIGINT` first and is killed by
it; the adopted arm admits that kill although a handler signal is `HandlerNext`. -/
theorem linux_restart_default_kill_witness (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) :
    ∃ (u : UserSide) (k : LinuxK),
      (linuxOS vvar vdso fa).HandlerNext k (1 : Nat) ⟨11⟩ ∧
      (linuxOS vvar vdso fa).CallOutcome u k (1 : Nat) (.restart .restartSys [] u)
        (.terminal ((linuxOS vvar vdso fa).killedBy ⟨2⟩)) := by
  let k : LinuxK := { v1QuietK 1 0#64 with
    sig := ⟨v1Action, fun _ => 0#64, fun t => if t = 1 then sigBit 2 ||| sigBit 11 else 0#64,
      0#64, fun _ => ⟨0#64, 0, 0#32⟩⟩ }
  let u : UserSide := userSide (default : IsaWitness.Std.State)
  have hn : (linuxOS vvar vdso fa).HandlerNext k (1 : Nat) ⟨11⟩ := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show ((if (1 : Nat) = 1 then sigBit 2 ||| sigBit 11 else 0#64) ||| 0#64) &&& sigBit 11 ≠
        0#64
      decide
    · show ¬ ((0#64 &&& sigBit 11) ≠ 0#64)
      decide
    · rintro (h | ⟨h, -⟩)
      · exact (by decide : (v1Action 11).handler ≠ 0#64) h
      · cases h
    · show (v1Action 11).handler ≠ 1#64
      decide
  have hd : (linuxOS vvar vdso fa).Deliverable k (1 : Nat) ⟨2⟩ := by
    refine ⟨?_, ?_⟩
    · show ((if (1 : Nat) = 1 then sigBit 2 ||| sigBit 11 else 0#64) ||| 0#64) &&& sigBit 2 ≠
        0#64
      decide
    · show ¬ ((0#64 &&& sigBit 2) ≠ 0#64)
      decide
  have hk : (linuxOS vvar vdso fa).DefaultKills k (1 : Nat) ⟨2⟩ false := by
    refine ⟨.inl ?_, ?_⟩
    · show (v1Action 2).handler = 0#64
      decide
    · show linuxDefault ⟨2⟩ = .terminate ∨ linuxDefault ⟨2⟩ = .core
      exact .inl rfl
  refine ⟨u, k, hn, rfl, fun _ _ => .inl rfl, fun va _ => ?_, fun _ _ => rfl,
    .inr (.inr ⟨⟨2⟩, hd, hk, rfl⟩)⟩
  cases h : u.map va with
  | none => exact .inl rfl
  | some e => exact .inr (.inr ⟨e, e, rfl, rfl, rfl, rfl, rfl, rfl⟩)

end OSWitness.Standard.RestartAdopt
end
