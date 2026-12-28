/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface
public import OSWitness.Machine.MultiCore
public import OSWitness.Contract.Laws
/-!
# The sequential premise (Doug D1578/D1580). The ONE trusted premise.

`SeqAArch64 O real D tidOf main x` is stated about one real run `x` of a SINGLE-THREADED deployment
(`SingleThread`: no thread other than `main` runs in `x`; a deployment that tries to create one
exits).
It is generic over the chip oracle and the deployment; nothing here names GB10.

Conclusion: one sequential run (`SeqRunK`) reproduces `x`: whole Sail cycles of the one thread,
each kernel event as one atomic `KernelStep`, each environment effect as one atomic `EnvAtomicStep`
at the kernel's write granularity (one aligned 8-byte word, or a content-preserving re-homing, or
lazy zeroing: probe 5b), an interrupt that becomes pending as one `EnvAtomicStep` that changes
nothing else (`ArrivalStep`), and a repark of the blocked thread as one stuttering `ReparkStep`
(Doug D2642 F2). The thread's user-visible state (`userSide`) after each of its steps equals `x`'s
(probe 5a). The run ends at `EndpointF` for the observed ending of the history (Doug D2642 F3):
with no stop, the final kernel state's output is `x.output`; with a terminal stop, the receipt
binds at the last boundary and the output is the final kernel state's output followed by the
recorded terminal writes. `Trust` quantifies over the deployment's receipt relation `Ending`,
which `EndingCovers` makes total.

The text without F2/F3 stays as `TrustV0` (legacy launch domain, end of this file).

No race hypothesis, no ghost plan and no synchronization set: with one thread there is nothing to
race with. The multi-threaded DRF-SC premise is a v2 draft (`Drafts/DrfSc`), not trusted.
`RealRun` is an abstract execution record; this premise is its only link to hardware.
Ledger: `Linux/Ledger/premises.tsv`.
-/
@[expose] public noncomputable section
namespace OSWitness.Deploy
open Sail OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The PA bytes of user buffers `bs` through the mappings at `s`. -/
def BufPA (s : State) (bs : List Buffer) (p : Nat) : Prop :=
  ∃ va e, InBuffers bs va ∧ userMap s va = some e ∧ e.pa = p

def Changed (st : RunStep) (p : Nat) : Prop := st.post.mem[p]? ≠ st.pre.mem[p]?

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- The entry `pre → t` is a synchronous SVC (Doug D2642, F1). An IRQ, FIQ or SError entry leaves
a stale ESR, so its EC alone does not identify a call. Same test as `OSContract.Event`. -/
def SvcEntry (pre t : State) : Prop :=
  (entryOf pre t).kind = .sync ∧ (entryOf pre t).ec = 0x15#6

/-- A kernel event as one atomic step of thread `st.n`, from kernel state `k` to `k'`. The call
footprint applies only to a synchronous SVC entry (`SvcEntry`, D2642 F1); an interrupt's
footprint is the bytes it changes. -/
def KernelStep (k k' : O.K) (st : RunStep) : Prop :=
  st.env = false ∧ ∃ reads writes sync spawns, st.kind = .atomic reads writes sync spawns ∧
  ∃ t, EntryStep real st.pre t ∧
    (O.Event st.pre t k (tidOf st.n) (.resume st.post (tidOf st.n) k') ∨
      (O.Event st.pre t k (tidOf st.n) (.block k') ∧ st.post = t)) ∧
    let svc := SvcEntry st.pre t
    let nr := callNr (userSide t)
    let args := callArgs (userSide t)
    (∀ p, reads p ↔ (svc ∧ BufPA st.pre (O.calls.readsOf nr args) p) ∨ Changed st p) ∧
    (∀ p, writes p ↔ (svc ∧ BufPA st.pre (O.calls.writesOf nr args) p) ∨ Changed st p) ∧
    (∀ p, sync p ↔ svc ∧ BufPA st.pre (O.calls.syncOf nr args) p) ∧
    (∀ m, spawns = some m → tidOf m ∈ O.threads.threads k' ∧ tidOf m ∉ O.threads.threads k)

/-- The registers a blocked thread is woken with, from its saved registers `r` (the entry
registers, so `X0` is the call's original argument), before the return to user (`ReturnAs`: signal
delivery or resume) (Doug spine change 2, option (ii), and Doug 14:0xZ):
- exactly `r` (a preempted or switched thread);
- `r` with only `X0` changed (a parked call's result: 0, -EINTR, -ETIMEDOUT, ...);
- a syscall restart (-ERESTARTSYS, -ERESTARTNOINTR, -ERESTARTNOHAND: `X0 := orig_x0`,
  `PC := PC - 4`, arch/arm64/kernel/signal.c:1651-1656), the contract's restart frame `rewound`;
- the restart-block restart (-ERESTART_RESTARTBLOCK, futex with a timeout): also
  `X8 := __NR_restart_syscall` = 128 (signal.c:1577-1582, :1689-1690; uapi asm-generic/unistd.h:358). -/
def WakeRegs (r r' : UserRegs) : Prop :=
  r' = r ∨ (∃ v : BitVec 64, r' = { r with gpr := fun j => if j.val = 0 then v else r.gpr j }) ∨
    (∃ u : UserSide, u.regs = r ∧ r' = (rewound u).regs) ∨
    ∃ u : UserSide, u.regs = r ∧
      r' = { (rewound u).regs with gpr := fun j => if j.val = 8 then 128#64 else r.gpr j }

/-- The kernel wakes thread `st.n`, blocked at `st.pre` (EL ≠ 0, its registers saved in `k`), as one
atomic step: it returns to the thread at `WakeRegs` of the saved registers, with the current
mappings and memory (Doug spine change 2, item 4). Its footprint is the bytes it changes. Only for calls
that deliver nothing after the wake. Describe a blocked read or write as one completed step. -/
def WakeStep (k k' : O.K) (st : RunStep) : Prop :=
  st.env = false ∧ ∃ reads writes sync, st.kind = .atomic reads writes sync none ∧
  st.pre.regs.PSTATE.EL ≠ 0#2 ∧
  ∃ r r', O.threads.saved k (tidOf st.n) = some r ∧ WakeRegs r r' ∧
    O.ReturnAs ⟨r', (userSide st.pre).map, (userSide st.pre).mem⟩ k (tidOf st.n)
      (.resume st.post (tidOf st.n) k') ∧
    (∀ p, reads p ↔ Changed st p) ∧ (∀ p, writes p ↔ Changed st p) ∧ (∀ p, ¬ sync p)

/-- DRAFT 5b: the bytes a step changes lie in one naturally aligned 8-byte PA word. -/
def OneWord (st : RunStep) : Prop := ∃ w, ∀ p, Changed st p → p / 8 = w

/-- Hardware raises an interrupt: `t` is `s` with an interrupt pending, and nothing else changed.
`__GIC_Pending` is the model's record of the interrupt the processor sees at its next step. A
program cannot read it. -/
def Arrives (s t : State) : Prop :=
  ∃ i : ArmFull.InterruptID, t = { s with regs := ArmFull.Register.__GIC_Pending.set (some i) s.regs }

/-- An interrupt becomes pending between two steps of the thread. The kernel state stays, the step
touches no memory, and no register other than the pending interrupt changes. It is allowed at
every boundary and for every deployment. -/
def ArrivalStep (k k' : O.K) (st : RunStep) : Prop :=
  st.env = true ∧ k' = k ∧ Arrives st.pre st.post ∧
  ∃ reads writes sync, st.kind = .atomic reads writes sync none ∧
    (∀ p, ¬ reads p) ∧ (∀ p, ¬ writes p) ∧ (∀ p, ¬ sync p)

/-- An environment effect as one atomic step of the kernel ENVIRONMENT AGENT (A-F7d, D1565) on
thread `st.n`'s view: a deployment effect that is one of the environment's own named effects (no
peer writes, V2). -/
def EffectStep (k k' : O.K) (st : RunStep) : Prop :=
  st.env = true ∧ ∃ reads writes sync, st.kind = .atomic reads writes sync none ∧
    D.envEffects k (tidOf st.n) (userSide st.pre) k' (userSide st.post) ∧
    EnvStepSC O k (tidOf st.n) (userSide st.pre) k' (userSide st.post) ∧
    -- DRAFT 5b: environment writes at the kernel's write granularity. A vvar/time-page, rseq-field
    -- or AF/DBM update is one aligned 8-byte word per step (a seqlock update is seq-odd, data
    -- words, seq-even), so a reader's seqlock retry is reproducible. Content-preserving re-homing
    -- and lazy zeroing stay single steps (the page is unmapped while they run).
    (ContentPreserving O k k' (userSide st.pre) (userSide st.post) ∨
      LazyZero O k k' (userSide st.pre) (userSide st.post) ∨ OneWord st) ∧
    -- G2 (D1678): an environment effect writes no register of the thread (vvar, AF/DBM, re-homing,
    -- lazy zeroing and rseq updates write memory or mappings only).
    st.post.regs = st.pre.regs ∧
    -- Doug 14:0xZ (spine change 2): an environment effect never changes the thread's saved
    -- registers (operating rule: no ptrace or debugger attach to the process; row D-NOPTRACE).
    O.threads.saved k' (tidOf st.n) = O.threads.saved k (tidOf st.n) ∧
    (∀ p, reads p ↔ Changed st p) ∧ (∀ p, writes p ↔ Changed st p) ∧ (∀ p, ¬ sync p)

/-- What may happen between two steps of the thread: an environment effect, or an interrupt
becomes pending. -/
def EnvAtomicStep (k k' : O.K) (st : RunStep) : Prop :=
  EffectStep O D tidOf k k' st ∨ ArrivalStep O k k' st

/-- The launch kernel state of `x`'s main thread. -/
def LaunchK (main : Nat) (x : RealRun) (k0 : O.K) : Prop :=
  ∃ s, x.start main = some s ∧ O.launch.init s k0 (tidOf main)

/-- D1578/D1580, burn-3 T1: the real run `x` is single-threaded. No hardware thread other than `main`
starts or has any state in it. A fact about the run, not the OS contract: the contract may well
allow thread creation (real Linux clone3 does); the deployment never does it (an attempt exits). -/
def SingleThread (main : Nat) (x : RealRun) : Prop :=
  ∀ n, n ≠ main → x.start n = none ∧ x.states n = []

/-- A live, actually blocked thread is descheduled and parked again without returning to
EL0: a pure stutter of state and kernel record (Doug D2642 F2; V HOLD 3751). A repark that
changes anything (saved or hidden registers, rseq registration, mask, lock flags, pending
signals, PE configuration) has no row and stays out of scope until it has its own reviewed
delta. -/
def ReparkStep (k k' : O.K) (st : RunStep) : Prop :=
  st.env = false ∧ ∃ reads writes sync, st.kind = .atomic reads writes sync none ∧
  st.pre.regs.PSTATE.EL ≠ 0#2 ∧ tidOf st.n ∈ O.threads.threads k ∧
  (∃ r, O.threads.saved k (tidOf st.n) = some r) ∧
  k' = k ∧ st.post = st.pre ∧ (∀ p, ¬ reads p) ∧ (∀ p, ¬ writes p) ∧ (∀ p, ¬ sync p)

/-- A sequential run of thread `main` with the kernel state threaded through it (`ks[i]` before step
`i`): every step is `main`'s; a cycle is a whole Sail cycle from EL0 to EL0 and keeps the kernel
state (a cycle that takes an exception is an entry and its kernel event; Doug spine change 2,
item 4); an atomic step is a kernel event, a wake of the blocked thread, an environment effect,
an interrupt that becomes pending (`ArrivalStep`), or a repark (`ReparkStep`, Doug D2642 F2), and
spawns no thread (burn-3 T1). -/
def SeqRunK (main : Nat) (x : RealRun) (k0 : O.K) (seq : List RunStep) (ks : List O.K) : Prop :=
  ks.length = seq.length + 1 ∧ ks[0]? = some k0 ∧
  SCRun real (fun i st => ∃ k k', ks[i]? = some k ∧ ks[i + 1]? = some k' ∧
    (KernelStep O real tidOf k k' st ∨ WakeStep O tidOf k k' st ∨
      EnvAtomicStep O D tidOf k k' st ∨ ReparkStep O tidOf k k' st)) x.init seq ∧
  StartsAt x.start seq ∧
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.n = main) ∧
  (∀ (i : Nat) (st : RunStep) (r w y : Nat → Prop) (sp : Option Nat), seq[i]? = some st →
    st.kind = .atomic r w y sp → sp = none) ∧
  (∀ (i : Nat) (st : RunStep) (k : O.K), seq[i]? = some st → st.kind = .cycle →
    ks[i]? = some k → ks[i + 1]? = some k) ∧
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.kind = .cycle →
    st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2)

/-- A-F7 grounding at a launch state `s` (Doug D2055 option (B), burn-3): the thread's footprint
and the synchronization locations are the declared ones, and no other thread has a footprint.
Later only `footprintCalls` change them. `footprint`/`syncLocs` read only the contract's ghost
records (Linux: `LinuxK.owner`/`syncSet`), so this pins the launch kernel record the run is read
through; it is not a fact `O.launch.init` gives (`V1Vacuity.launchFootprints_false`).

With no peer footprint and (in v1) no synchronization location, `PeerWrite` (the per-thread-view
disjunct of `EnvStep`, Env.lean) admits no memory change. The kernel's own asynchronous writes are
not peer writes: vvar/vDSO data is `VvarUpdate` (Env.lean, confined to `provided.kernelRegions`,
Linux `timeOK` in Linux/Vdso.lean); the registered rseq area is `RseqUpdate` (Contract/Rseq.lean);
signal frames are written by the delivering kernel event (`signals.deliver`, Contract/Event.lean).
The trusted shape uses `EnvStepSC`, which has no `PeerWrite` disjunct at all. -/
def LaunchGroundAt (s : State) (k : O.K) (tid : O.Tid) : Prop :=
  (∀ va, O.threads.footprint k tid va ↔ InBuffers (D.launchCfg.footprint0 s) va) ∧
  (∀ tid' va, tid' ≠ tid → ¬ O.threads.footprint k tid' va) ∧
  (∀ va, O.threads.syncLocs k va ↔ InBuffers (D.launchCfg.syncLocs0 s) va)

/-- The launch kernel record of `x`'s main thread is grounded at its launch state. -/
def LaunchGround (main : Nat) (x : RealRun) (k0 : O.K) : Prop :=
  ∀ s, x.start main = some s → LaunchGroundAt O D s k0 (tidOf main)

/-! ### The end of a run (Doug D2642 F3, F5)

The terminal receipt of a history is separate from the live list. The kernel outcome has no
post record, so the final effects and output are observed independently. -/

/-- Boundary `i` of a sequential run from `s`: `s` at zero, otherwise the preceding post. -/
def cutBoundary (s : State) (xs : List RunStep) : Nat → Option State
  | 0 => some s
  | j+1 => xs[j]?.map (·.post)

inductive StopSource where
  | entry (t : State)
  | wake (saved restored : UserRegs)
  | external (sig : Signal)

/-- Why the process ended, as the deployment's receipt records it (for Linux, exit status,
signal and SIGSYS `si_code`). Covers every terminal reason, not only the three narrowed ones.

`notCovered` is no end of the process (D4769). A run is recorded up to its first call with an effect, at once or later,
that our rules don't describe. States, memory and output are those before the call; what the call or a program
started by it prints is not in the output. If one of several threads makes the call, the record ends for all. Such a
record is marked as not covered, never as a run that still goes on.

`replaced`: the program has started another one in its place (`execve`). The record ends at this call. States and output
are those before the call, and so is the memory, except for the words that Linux also writes when a thread ends
(`clear_child_tid`, robust futexes). What the new program does or prints is not in it. It ends for all threads: what they
did until Linux stopped them stands before the call. -/
inductive StopCause where
  | exitCall
  | seccompKill
  | externalKill
  | fatalSignal
  | notCovered
  | replaced

/-- The observed terminal stop of one history, with the recorded cause and the exact terminal
writes per output stream (F3, F5). The receipt is the observed ending of one history (`Ending`
in `Trust`), never chosen inside an existential. Its fidelity is premise evidence. -/
structure Stop where
  pre : State
  via : StopSource
  reason : Termination
  finalMem : PhysMem
  writes : Nat → Prop
  output : List (BitVec 8) × List (BitVec 8)
  cause : StopCause
  termOut : List (BitVec 8) × List (BitVec 8)

/-- The stop is admitted by the contract. The external branch checks only the admitted cause.
Occurrence and effects of an independent kill (including during a park) require the external
receipt. This branch gives no EntryStep or CallStep. -/
def Stop.Admitted (tid : O.Tid) (k : O.K) (z : Stop) : Prop :=
  match z.via with
  | .entry t => EntryStep real z.pre t ∧ O.Event z.pre t k tid (.terminal z.reason)
  | .wake r r' =>
    z.pre.regs.PSTATE.EL ≠ 0#2 ∧ O.threads.saved k tid = some r ∧ WakeRegs r r' ∧
      O.ReturnAs ⟨r', (userSide z.pre).map, (userSide z.pre).mem⟩ k tid (.terminal z.reason)
  | .external sig => O.exits.externalKill k sig ∧ z.reason = O.killedBy sig

/-- The deployment supplies the local terminal effect law, including attribution of the
outcome, footprint and final bytes. The outside-write frame is explicit even for a stop with
no successor. -/
def Endpoint (tid : O.Tid) (effects : O.K → O.Tid → Stop → Prop) (k : O.K) (s : State)
    (x : RealRun) : Option Stop → Prop
  | none => O.Output k = x.output
  | some z => (s.regs = z.pre.regs ∧ s.mem = z.pre.mem) ∧ z.Admitted O real tid k ∧
      effects k tid z ∧ (∀ a, ¬ z.writes a → z.finalMem[a]? = z.pre.mem[a]?) ∧
      z.output = x.output

/-- If the program ends at an entry that is no system call (a fault or an interrupt), the end prints nothing. -/
def Stop.QuietOutsideCalls (z : Stop) : Prop :=
  ∀ t, z.via = .entry t → ¬ SvcEntry z.pre t → z.termOut = ([], [])

/-- The recorded cause agrees with the stop for every reason. An exit prints nothing itself, and neither does a call that
seccomp refuses with a kill. For a signal that ends the program this is said only at an entry that is no system call: in
the middle of a `write`, bytes can be out already, and they are in `termOut`. Nothing is said for a program that ends
while a call waits (`.wake`), or by a kill that is recorded without an entry (`.external`).

This is for a program with one thread. With several, another thread can be in the middle of a write. And it counts on
`notCovered`: Linux may still finish the work of `io_submit` or io_uring while the program exits, but the record of such a
program ends at that call, so it never ends with an exit. -/
def CauseOK (k : O.K) (tid : O.Tid) (z : Stop) : Prop :=
  match z.cause with
  | .exitCall => (∃ t, z.via = .entry t) ∧ (∃ code, z.reason = .exited code) ∧ z.termOut = ([], [])
  | .seccompKill => ∃ t, z.via = .entry t ∧ SvcEntry z.pre t ∧
      O.SvcEvent (userSide t) k tid (.terminal z.reason) ∧
      (O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killThread ∨
       O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killProcess ∨
       ∃ sig, O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killBySignal sig) ∧
      z.termOut = ([], [])
  | .externalKill => (∃ sig, O.exits.externalKill k sig ∧ z.reason = O.killedBy sig) ∧ z.QuietOutsideCalls
  | .fatalSignal => (∃ sig core, z.reason = .killed sig core) ∧ z.QuietOutsideCalls
  | .notCovered => ∃ t, z.via = .entry t ∧ SvcEntry z.pre t ∧ z.reason = .notCovered ∧
      O.SvcEvent (userSide t) k tid (.terminal z.reason) ∧ (∀ p, ¬ z.writes p) ∧ z.termOut = ([], [])
  | .replaced => ∃ t, z.via = .entry t ∧ SvcEntry z.pre t ∧ (∃ path argv envp, z.reason = .replaced path argv envp) ∧
      O.SvcEvent (userSide t) k tid (.terminal z.reason) ∧ z.termOut = ([], [])

/-- F3 terminal law. Output is exactly the last kernel state's output followed by the
recorded terminal writes per stream. Memory writes lie in the OS terminal footprint `termFP`
(for Linux the `clear_child_tid` word and robust-list entries). The cause agrees with the
stop. -/
def TerminalLaw (termFP : O.K → O.Tid → Nat → Prop) (k : O.K) (tid : O.Tid) (z : Stop) :
    Prop :=
  z.output = ((O.Output k).1 ++ z.termOut.1, (O.Output k).2 ++ z.termOut.2) ∧
  (∀ p, z.writes p → termFP k tid p) ∧ CauseOK O k tid z

/-- The end of a run: no stop, or the stop with the `Endpoint` facts (boundary,
`Stop.Admitted`, frame, observed output) and `TerminalLaw`. -/
def EndpointF (termFP : O.K → O.Tid → Nat → Prop) (tid : O.Tid) (k : O.K) (s : State)
    (x : RealRun) : Option Stop → Prop
  | none => O.Output k = x.output
  | some z => Endpoint O real tid (fun _ _ _ => True) k s x (some z) ∧
      TerminalLaw O termFP k tid z

/-- The trusted statement about one run (Doug D1578/D1580): sequential AArch64 on one real run
`x` of a single-threaded deployment, read from a launch kernel record grounded at the declared
footprint and synchronization locations (D2055). Trusted only for executions of the deployment,
through `Trust` (D1583).

Doug D2642 F3: the run ends at `EndpointF` at the last raw boundary (start registers with
`x.init` at boundary zero, so empty and environment-only runs and trailing environment steps are
covered) for the observed ending `z` of this history. `z` is a parameter, not a function of
`x`. A live prefix and an independent kill with no output can erase to the same `RealRun`, so
the ending is never recomputed from `x` (V 2657). -/
def SeqAArch64 (termFP : O.K → O.Tid → Nat → Prop) (z : Option Stop)
    (main : Nat) (x : RealRun) : Prop :=
  SingleThread main x →
  ∃ k0 seq ks kf, LaunchK O tidOf main x k0 ∧ LaunchGround O D tidOf main x k0 ∧
    SeqRunK O real D tidOf main x k0 seq ks ∧
    (threadStates seq main).map userSide = (x.states main).map userSide ∧
    ks.getLast? = some kf ∧
    ∃ s0 sEnd, x.start main = some s0 ∧
      cutBoundary { s0 with mem := x.init } seq seq.length = some sEnd ∧
      EndpointF O real termFP (tidOf main) kf sEnd x z

/-- The SECOND trusted premise (Doug D1585): every execution of the deployment is single-threaded.
A deployment fact, evidenced by the ledger (measurement, static census, seccomp). -/
abbrev ExecSingleThread (main : Nat) : Prop := ∀ x, D.Executes x → SingleThread main x

/-- THE trusted premise, in its hypothesis shape (Doug D1583): every execution of the deployment
(`D.Executes x`) satisfies `SeqAArch64` for each of its observed endings. End-to-end statements
take `ExecSingleThread D main → Trust D main → ∀ x, D.Executes x → P x` (D1585).

Doug D2642 F3: `Ending x z` is the deployment's receipt relation, fixed before any witness: `z`
is an actual observed ending of execution `x` (a relation, so two histories that erase to the
same `x` keep their own endings). Every receipt is covered. -/
abbrev Trust (termFP : O.K → O.Tid → Nat → Prop) (Ending : RealRun → Option Stop → Prop)
    (main : Nat) : Prop :=
  ∀ x, D.Executes x → ∀ z, Ending x z → SeqAArch64 O real D tidOf termFP z main x

/-! ### Legacy launch-domain premise (before D2642 F2/F3)

The premise without F2 and F3: no `ReparkStep`, and the run ends with `O.Output kf = x.output`.
F1 is included: `KernelStep` is the D2642 text here too (Doug D2644: F1 flows into the legacy
family), so this is not the pre-D2642 meaning. Cited only by the D1678 obligation
`SeqViewSound` and the signed `Deploy/MemLink` family (Doug D2644: legacy, superseded by SealX
rev3 462b1f35 and `V1SealHardware`; boss: option A). Removed when nothing cites it. -/

/-- `SeqRunK` without D2642 F2 (F1 included). -/
def SeqRunKV0 (main : Nat) (x : RealRun) (k0 : O.K) (seq : List RunStep) (ks : List O.K) : Prop :=
  ks.length = seq.length + 1 ∧ ks[0]? = some k0 ∧
  SCRun real (fun i st => ∃ k k', ks[i]? = some k ∧ ks[i + 1]? = some k' ∧
    (KernelStep O real tidOf k k' st ∨ WakeStep O tidOf k k' st ∨
      EnvAtomicStep O D tidOf k k' st)) x.init seq ∧
  StartsAt x.start seq ∧
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.n = main) ∧
  (∀ (i : Nat) (st : RunStep) (r w y : Nat → Prop) (sp : Option Nat), seq[i]? = some st →
    st.kind = .atomic r w y sp → sp = none) ∧
  (∀ (i : Nat) (st : RunStep) (k : O.K), seq[i]? = some st → st.kind = .cycle →
    ks[i]? = some k → ks[i + 1]? = some k) ∧
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.kind = .cycle →
    st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2)

/-- `SeqAArch64` without D2642 F2/F3 (F1 included). -/
def SeqAArch64V0 (main : Nat) (x : RealRun) : Prop :=
  SingleThread main x →
  ∃ k0 seq ks kf, LaunchK O tidOf main x k0 ∧ LaunchGround O D tidOf main x k0 ∧
    SeqRunKV0 O real D tidOf main x k0 seq ks ∧
    (threadStates seq main).map userSide = (x.states main).map userSide ∧
    ks.getLast? = some kf ∧ O.Output kf = x.output

/-- `Trust` without D2642 F2/F3 (F1 included). -/
abbrev TrustV0 (main : Nat) : Prop := ∀ x, D.Executes x → SeqAArch64V0 O real D tidOf main x

/-- Deployment obligation beside `Trust` (V 8177): every execution has an observed ending,
`none` for a live history included. Without it an empty `Ending` makes `Trust` vacuous.
Consumers take `EndingCovers` together with `Trust`. Its evidence is the deployment's receipt
source, fixed before any witness. -/
def EndingCovers (Ending : RealRun → Option Stop → Prop) : Prop :=
  ∀ x, D.Executes x → ∃ z, Ending x z

end OSWitness.Deploy
end
