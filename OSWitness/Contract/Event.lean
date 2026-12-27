/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Spec
public import OSWitness.Machine.MultiCore
/-!
# The kernel event, from the clause families (DESIGN §5; burn-3 R1). Definitions only.

`O.Event s t k tid o`: the exception entry `s → t` of thread `tid` (an `EntryStep`) with kernel
state `k` ends in outcome `o`. The event is classified by its `Entry`: an SVC (EC 0x15) goes through
the seccomp decision and then the call row for the number in X8, with the arguments in X0-X5. Any
other entry goes through the fault classes (C3). An external kill (A-F9) may end any event. A
completed call must obey the frame rule and edit regions only in its `mapEdits`. The return to user
delivers a deliverable signal (C4), or resumes the thread at exactly its user side, or switches to a
peer (C6). The user side is `userSide t`, read at the entry state (PC = ELR, flags = SPSR).
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open Sail ArmFull OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The kernel state an outcome carries. -/
def EventOutcome.kOf {K Tid : Type} : EventOutcome K Tid → Option K
  | .resume _ _ k' => some k'
  | .block k' => some k'
  | .terminal _ => none

/-- The call number and arguments (X0-X5) at an SVC entry. The number is X8 modulo 2^32: arm64
dispatches on, and seccomp reports (`seccomp_data.nr`), the low 32 bits of X8 (Doug D2191;
`Linux/CallNrFacts`). -/
def callNr (u : UserSide) : Nat := (u.regs.gpr 8).toNat % 2 ^ 32

def callArgs (u : UserSide) : Fin 6 → BitVec 64 := fun j => u.regs.gpr ⟨j.val, by omega⟩

/-- Registers after an emulated `MRS`: the target `Xt` (ESR ISS bits 9:5; 31 is XZR) gets `v`,
PC moves past the instruction, and BTYPE is 0, as after every instruction that isn't an indirect jump (Linux:
arch/arm64/kernel/traps.c:375; measured on GB10). -/
def emulatedRegs (ent : Entry) (v : BitVec 64) (r : UserRegs) : UserRegs :=
  let rt := (ent.esr.extractLsb' 5 5).toNat
  { r with gpr := fun j => if j.val = rt then v else r.gpr j, pc := r.pc + 4#64, btype := 0#2 }

/-- Registers at a restarted call: PC back on the `SVC`, all else (X0 = first argument) kept. -/
def rewound (u : UserSide) : UserSide := { u with regs := { u.regs with pc := u.regs.pc - 4#64 } }

variable (O : OSContract)

def OSContract.Deliverable (k : O.K) (tid : O.Tid) (sig : Signal) : Prop :=
  O.signals.pending k tid sig ∧ ¬ O.signals.blocked k tid sig

/-- The default action applies: no handler is installed, or (Doug D1596, Linux
`force_sig_info_to_task`) the signal is forced and is blocked or ignored (`SIG_IGN` = 1), so the
action is reset to the default. -/
def OSContract.DefaultApplies (k : O.K) (tid : O.Tid) (sig : Signal) (forced : Bool) : Prop :=
  (O.signals.action k sig).handler = 0 ∨
    (forced = true ∧ (O.signals.blocked k tid sig ∨ (O.signals.action k sig).handler = 1))

/-- A signal is about to be delivered to an installed handler (not `SIG_DFL`, not `SIG_IGN`). -/
def OSContract.HandlerNext (k : O.K) (tid : O.Tid) (sig : Signal) : Prop :=
  O.Deliverable k tid sig ∧ ¬ O.DefaultApplies k tid sig false ∧
    (O.signals.action k sig).handler ≠ 1

/-- The default action applies and ends the process. -/
def OSContract.DefaultKills (k : O.K) (tid : O.Tid) (sig : Signal) (forced : Bool) : Prop :=
  O.DefaultApplies k tid sig forced ∧
    (O.signals.defaultAction sig = .terminate ∨ O.signals.defaultAction sig = .core)

def OSContract.killedBy (sig : Signal) : Termination :=
  .killed sig (match O.signals.defaultAction sig with | .core => true | _ => false)

/-- One delivery attempt of `sig` to `tid` at user side `u`, `forced` (a fault or seccomp trap) or
not: the default kill; or the handler frame cannot be written, and the process is killed by
`frameFailSig` (D1596); or the delivery step (handler entry, or no handler). -/
def OSContract.DeliverCore (u : UserSide) (k : O.K) (tid : O.Tid) (sig : Signal) (forced : Bool)
    (o : EventOutcome O.K O.Tid) : Prop :=
  (O.DefaultKills k tid sig forced ∧ o = .terminal (O.killedBy sig)) ∨
  (¬ O.DefaultKills k tid sig forced ∧ O.signals.frameFails u k tid sig ∧
    o = .terminal (O.killedBy O.signals.frameFailSig)) ∨
  (¬ O.DefaultKills k tid sig forced ∧
    ∃ t k', O.signals.deliver u k tid sig (userSide t) k' ∧ O.resumeInv t k' tid ∧
      o = .resume t tid k')

/-- F11: the handler frame for `sig`, a signal other than `frameFailSig` that does not kill by
default, cannot be written. -/
def OSContract.FrameFailForces (u : UserSide) (k : O.K) (tid : O.Tid) (sig : Signal)
    (forced : Bool) : Prop :=
  sig ≠ O.signals.frameFailSig ∧ ¬ O.DefaultKills k tid sig forced ∧ O.signals.frameFails u k tid sig

/-- Delivering one signal, `sig` (F11). Others may follow in the same return, see `Deliver`. When the
handler frame for a signal other than `frameFailSig` cannot be
written, `sig` is consumed and the OS forces `frameFailSig` (Linux: `signal_setup_done` ->
`force_sigsegv` -> `force_sig(SIGSEGV)`, which the installed handler can catch), from the user side
the failed setup left (`frameFailWrites`); only a failed frame for `frameFailSig` itself kills
(`force_fatal_sig`). Otherwise one attempt, `DeliverCore`. The forced `frameFailSig` is the next
signal delivered (Linux `dequeue_synchronous_signal` picks it first unless an earlier synchronous
signal is still queued; burn-3 l1). -/
def OSContract.DeliverOne (u : UserSide) (k : O.K) (tid : O.Tid) (sig : Signal) (forced : Bool)
    (o : EventOutcome O.K O.Tid) : Prop :=
  (O.FrameFailForces u k tid sig forced ∧ ∃ k₁ u₁, O.signals.dequeue k tid sig k₁ ∧
    O.signals.frameFailWrites u k tid sig u₁ ∧ O.DeliverCore u₁ k₁ tid O.signals.frameFailSig true o) ∨
  (¬ O.FrameFailForces u k tid sig forced ∧ O.DeliverCore u k tid sig forced o)

/-- Delivering `sig` and then any number of other signals before the thread runs again. Linux goes on until no
deliverable signal is left (kernel/entry/common.c:41-82; measured on GB10), so one return to the program can drop
several ignored signals or set up several handler frames. The next frame then saves the registers of the handler
before it. This definition may also stop earlier.

Not modelled: an earlier fault signal. Suppose a SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGFPE or SIGSYS with
a positive `si_code` is already in the thread's own queue, and then a different signal is forced.
Linux takes the earlier one first. Linux 7.0.0-1019 (GB10) does this even if the earlier signal is
blocked (kernel/signal.c:683-690), and runs its handler if the handler's mask holds the forced
signal (measured on GB10). If the earlier signal has no handler, the process ends by that signal and
not by the forced one (read in the same loop, not measured). Linux commit 4bd3a0e8e53d makes the
loop skip blocked signals. That kernel does not have it. So for this kernel, use `Deliver` with
`forced = true` only where no such signal is queued. Another process can queue one, too: a SIGSEGV that it sends
waits if it is blocked. If the program then has a real SIGSEGV fault, Linux doesn't queue the fault's own signal
(kernel/signal.c:1063), and a waiting SIGILL, SIGTRAP or SIGBUS can come first. -/
inductive OSContract.Deliver : UserSide → O.K → O.Tid → Signal → Bool → EventOutcome O.K O.Tid → Prop
  | one {u k tid sig forced o} : O.DeliverOne u k tid sig forced o → Deliver u k tid sig forced o
  /-- Another signal follows. It is deliverable in the kernel state after the first one. The state `t` in between is
  no real return: the thread doesn't run there. -/
  | more {u k tid sig forced t k₁ sig₂ o} : O.DeliverOne u k tid sig forced (.resume t tid k₁) →
      O.Deliverable k₁ tid sig₂ → Deliver (userSide t) k₁ tid sig₂ false o → Deliver u k tid sig forced o

/-- What holds for one delivery and carries over from one to the next holds for `Deliver`. -/
theorem OSContract.Deliver.fold {O : OSContract}
    {R : UserSide → O.K → O.Tid → Signal → Bool → EventOutcome O.K O.Tid → Prop}
    (one : ∀ {u k tid sig forced o}, O.DeliverOne u k tid sig forced o → R u k tid sig forced o)
    (more : ∀ {u k tid sig forced t k₁ sig₂ o}, O.DeliverOne u k tid sig forced (.resume t tid k₁) →
      O.Deliverable k₁ tid sig₂ → R (userSide t) k₁ tid sig₂ false o → R u k tid sig forced o)
    {u : UserSide} {k : O.K} {tid : O.Tid} {sig : Signal} {forced : Bool} {o : EventOutcome O.K O.Tid}
    (h : O.Deliver u k tid sig forced o) : R u k tid sig forced o := by
  induction h with
  | one h => exact one h
  | more h hd _ ih => exact more h hd ih

/-- Return to `tid` at `u`: a deliverable signal is delivered, otherwise `tid` resumes at exactly
`u` with `k`. -/
def OSContract.ReturnAs (u : UserSide) (k : O.K) (tid : O.Tid) (o : EventOutcome O.K O.Tid) :
    Prop :=
  ((∀ sig, ¬ O.Deliverable k tid sig) ∧ ∃ t, userSide t = u ∧ O.resumeInv t k tid ∧
    o = .resume t tid k) ∨
  (∃ sig, O.Deliverable k tid sig ∧ O.Deliver u k tid sig false o)

/-- `tid` stops running (its registers saved): the kernel idles, or returns to a peer at its saved
registers (memory and mappings are shared). -/
def OSContract.SwitchFrom (u : UserSide) (k : O.K) (tid : O.Tid) (o : EventOutcome O.K O.Tid) :
    Prop :=
  o = .block (O.threads.save k tid u.regs) ∨
  ∃ tid' r, tid' ≠ tid ∧ tid' ∈ O.threads.threads (O.threads.save k tid u.regs) ∧
    O.threads.saved (O.threads.save k tid u.regs) tid' = some r ∧
    O.ReturnAs ⟨r, u.map, u.mem⟩ (O.threads.save k tid u.regs) tid' o

def OSContract.ReturnToUser (u : UserSide) (k : O.K) (tid : O.Tid)
    (o : EventOutcome O.K O.Tid) : Prop :=
  O.ReturnAs u k tid o ∨ O.SwitchFrom u k tid o

/-- How a call result ends the event. A completed call is framed and edits regions only in its
`mapEdits`, and keeps the content the process owns (resident or stored) outside its writes and
map edits, so residency changes during the call are allowed (D1568); a blocked call parks the
thread. An interrupted call is framed after its writes (registers and mappings kept, memory changed
only in the writes, content kept outside them; D1596) and continues by the OS's restart table
`signals.restart` (Doug D2269): with no signal about to be delivered to a handler, from
`restart kind none u'` (it may still be switched out, and a default action still applies through
`ReturnAs`); or the handler's signal `sig` is delivered from
`restart kind (some (action sig)) u'`; or a deliverable signal whose default action kills ends the
process, whatever the continuation (Linux `next_signal`, kernel/signal.c:215-219, dequeues the
lowest-numbered pending signal first, so a default kill may precede a handler; burn-3 MED-1). -/
def OSContract.CallOutcome (u : UserSide) (k : O.K) (tid : O.Tid) :
    CallResult O.K → EventOutcome O.K O.Tid → Prop
  | .done e u', o => e.FramedSsbs u u' ∧ O.space.RegionsConfined k e ∧
      (∀ va, ¬ InBuffersT e.writes va → ¬ InBuffersT e.mapEdits va →
        O.space.content e.k' u' va = O.space.content k u va) ∧
      O.ReturnToUser u' e.k' tid o
  | .block key, o => O.SwitchFrom u (O.threads.park k tid key) tid o
  | .restart kind ws u', o => u'.regs = u.regs ∧ MemConfinedRes ws u.mem u'.mem ∧
      MapConfinedRes [] u.map u'.map ∧
      (∀ va, ¬ InBuffersT ws va → O.space.content k u' va = O.space.content k u va) ∧
      (((∀ sig, ¬ O.HandlerNext k tid sig) ∧
          O.ReturnToUser (O.signals.restart kind none u') k tid o) ∨
        (∃ sig, O.HandlerNext k tid sig ∧
          O.Deliver (O.signals.restart kind (some (O.signals.action k sig)) u') k tid sig false o) ∨
        ∃ sig, O.Deliverable k tid sig ∧ O.DefaultKills k tid sig false ∧
          o = .terminal (O.killedBy sig))
  | .terminal t, o => o = .terminal t

/-- The signal return (D1598): the user side and `K` are restored from the frame
(`signals.sigreturn`, with the kernel's checks) and the thread returns to user. If no restore is
admitted (a bad frame), a forced `frameFailSig` (Linux: `arm64_notify_segfault`, SIGSEGV) is
delivered at `u`. -/
def OSContract.SigreturnEvent (u : UserSide) (k : O.K) (tid : O.Tid) (o : EventOutcome O.K O.Tid) :
    Prop :=
  (∃ u' k', O.signals.sigreturn u k tid u' k' ∧ O.ReturnToUser u' k' tid o) ∨
  ((¬ ∃ u' k', O.signals.sigreturn u k tid u' k') ∧ O.Deliver u k tid O.signals.frameFailSig true o)

/-- An SVC: the seccomp decision, then the signal return (D1598) or the row for the number (unknown
numbers return `enosys`). A seccomp kill ends the process here. Linux forces SIGSYS for it when it
ends the whole process, so the note at `OSContract.Deliver` applies: with an earlier fault signal
queued, a handler ran and the process stayed alive (measured on GB10, 7.0.0-1019). Linux strict mode
ends the thread with SIGKILL instead (`killBySignal`). -/
def OSContract.SvcEvent (u : UserSide) (k : O.K) (tid : O.Tid) (o : EventOutcome O.K O.Tid) :
    Prop :=
  match O.calls.seccomp k (callNr u) (callArgs u) with
  | .allow | .log =>
    if callNr u = O.calls.nrSigreturn then O.SigreturnEvent u k tid o else
    match O.calls.row (callNr u) with
    | some row => ∃ res, row ⟨callArgs u, u, k, tid⟩ res ∧ O.CallOutcome u k tid res o
    | none => ∃ u', O.CallOutcome u k tid (.done ⟨.err O.calls.enosys, [], [], k, none⟩ u') o
  | .errno e => ∃ u', O.CallOutcome u k tid (.done ⟨.err e, [], [], k, none⟩ u') o
  | .killThread | .killProcess => o = .terminal (.killed O.calls.sigsys true)
  | .killBySignal sig => o = .terminal (O.killedBy sig)
  | .trap => O.Deliver u k tid O.calls.sigsys true o

/-- Any other entry, by its fault class (C3). -/
def OSContract.FaultEvent (ent : Entry) (u : UserSide) (k : O.K) (tid : O.Tid)
    (o : EventOutcome O.K O.Tid) : Prop :=
  ∃ cls, O.faults.classify ent k tid cls ∧
    match cls with
    | .resolved => ∃ k' u', O.faults.resolve ent k tid k' ∧ u'.regs = u.regs ∧
        (∀ va, O.space.region k' va = O.space.region k va) ∧
        (∀ va, O.space.content k' u' va = O.space.content k u va) ∧ O.ReturnToUser u' k' tid o
    | .emulated => ∃ v, O.faults.emulatedValue ent k v ∧
        O.ReturnToUser { u with regs := emulatedRegs ent v u.regs } k tid o
    | .unresolved sig => O.Deliver u k tid sig true o
    | .silent => ∃ u' k', O.faults.silent u k tid u' k' ∧ O.ReturnToUser u' k' tid o

/-- An asynchronous entry (IRQ, FIQ, SError; D1596), by its fault class: it is handled silently
and returns to user (where a pending signal may be delivered), or it raises a forced signal (an
SError). Never a call, and never resolved or emulated. -/
def OSContract.AsyncEvent (ent : Entry) (u : UserSide) (k : O.K) (tid : O.Tid)
    (o : EventOutcome O.K O.Tid) : Prop :=
  ∃ cls, O.faults.classify ent k tid cls ∧
    match cls with
    | .silent => ∃ u' k', O.faults.silent u k tid u' k' ∧ O.ReturnToUser u' k' tid o
    | .unresolved sig => O.Deliver u k tid sig true o
    | .resolved | .emulated => False

/-- The kernel event from the exception entry `s → t` of thread `tid`. The entry kind is read
before the class (D1596): only a synchronous entry is an SVC or a fault. -/
def OSContract.Event (s t : State) (k : O.K) (tid : O.Tid) (o : EventOutcome O.K O.Tid) : Prop :=
  (∃ sig, O.exits.externalKill k sig ∧ o = .terminal (O.killedBy sig)) ∨
  (if (entryOf s t).kind = .sync then
     (if (entryOf s t).ec = 0x15#6 then O.SvcEvent (userSide t) k tid o
      else O.FaultEvent (entryOf s t) (userSide t) k tid o)
   else O.AsyncEvent (entryOf s t) (userSide t) k tid o)

/-- A-F7 (D1548): what peers of `tid` do to its user side while it runs at EL0. They write only
their own footprints and the synchronization locations; `tid`'s registers and mappings are kept.
Per thread, this view rests on the v2 draft premise `Drafts.DrfScAArch64` (multi-threaded; not trusted in v1, which is single-threaded: `Deploy.SeqAArch64`). A peer's kernel calls are
its own events (`resume` names the `Tid`). TODO(C6): a peer's mapping edits while `tid` runs. -/
def OSContract.PeerWrite (k : O.K) (tid : O.Tid) (u u' : UserSide) : Prop :=
  u'.regs = u.regs ∧ u'.map = u.map ∧
    ∀ va, u'.mem va ≠ u.mem va →
      O.threads.syncLocs k va ∨ ∃ tid', tid' ≠ tid ∧ O.threads.footprint k tid' va

/-- A-F7 guarantee for one EL0 cycle `s → s'` of thread `tid` at kernel state `k` (burn-3 V5:
per step, not over all states). The cycle changes user memory only in `tid`'s footprint and the
synchronization locations. Every data access it makes to a declared synchronization location (PA
through the mappings at `s`) is an LDAR/STLR-family access (A-F7c, A-F7e). An obligation on the code, imposed only
at the configurations a run reaches (`Drafts.RunGuarantees`). Rely (`PeerWrite`) follows
(`Contract.peerWrite_of_guarantee`). -/
def OSContract.CycleGuarantee (k : O.K) (tid : O.Tid) (s s' : State) : Prop :=
  (∀ va, userMem s' va ≠ userMem s va → O.threads.footprint k tid va ∨ O.threads.syncLocs k va) ∧
  (∀ e ∈ s'.events.toList.drop s.events.size, ∀ p va me,
    (readsPA e p ∨ writesPA e p) → O.threads.syncLocs k va → userMap s va = some me →
    me.pa = p → SyncAccessAt s e)

/-- A-F7 guarantee for one call: the buffers call `nr` with `args` declares it writes lie in the
caller's footprint or the synchronization locations after the call (`k'`, so `mmap` may write its
new range). Over their top-byte closure (`InBuffersT`, D2476): under TBI a write to a buffer is seen
at every alias of it, which therefore must be the caller's too. -/
def OSContract.CallGuarantee (k' : O.K) (tid : O.Tid) (nr : Nat) (args : Fin 6 → BitVec 64) :
    Prop :=
  ∀ va, InBuffersT (O.calls.writesOf nr args) va →
    O.threads.footprint k' tid va ∨ O.threads.syncLocs k' va

end OSWitness.Contract
end
