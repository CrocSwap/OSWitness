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
lazy zeroing: probe 5b). The thread's user-visible state (`userSide`) after each of its steps equals
`x`'s (probe 5a), and the final kernel state's output is `x.output`.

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
mappings and memory (Doug spine change 2, item 4). Its footprint is the bytes it changes. -/
def WakeStep (k k' : O.K) (st : RunStep) : Prop :=
  st.env = false ∧ ∃ reads writes sync, st.kind = .atomic reads writes sync none ∧
  st.pre.regs.PSTATE.EL ≠ 0#2 ∧
  ∃ r r', O.threads.saved k (tidOf st.n) = some r ∧ WakeRegs r r' ∧
    O.ReturnAs ⟨r', (userSide st.pre).map, (userSide st.pre).mem⟩ k (tidOf st.n)
      (.resume st.post (tidOf st.n) k') ∧
    (∀ p, reads p ↔ Changed st p) ∧ (∀ p, writes p ↔ Changed st p) ∧ (∀ p, ¬ sync p)

/-- DRAFT 5b: the bytes a step changes lie in one naturally aligned 8-byte PA word. -/
def OneWord (st : RunStep) : Prop := ∃ w, ∀ p, Changed st p → p / 8 = w

/-- An environment effect as one atomic step of the kernel ENVIRONMENT AGENT (A-F7d, D1565) on
thread `st.n`'s view: a deployment effect that is one of the environment's own named effects (no
peer writes, V2). -/
def EnvAtomicStep (k k' : O.K) (st : RunStep) : Prop :=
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

/-- The launch kernel state of `x`'s main thread. -/
def LaunchK (main : Nat) (x : RealRun) (k0 : O.K) : Prop :=
  ∃ s, x.start main = some s ∧ O.launch.init s k0 (tidOf main)

/-- D1578/D1580, burn-3 T1: the real run `x` is single-threaded. No hardware thread other than `main`
starts or has any state in it. A fact about the run, not the OS contract: the contract may well
allow thread creation (real Linux clone3 does); the deployment never does it (an attempt exits). -/
def SingleThread (main : Nat) (x : RealRun) : Prop :=
  ∀ n, n ≠ main → x.start n = none ∧ x.states n = []

/-- A sequential run of thread `main` with the kernel state threaded through it (`ks[i]` before step
`i`): every step is `main`'s; a cycle is a whole Sail cycle from EL0 to EL0 and keeps the kernel
state (a cycle that takes an exception is an entry and its kernel event; Doug spine change 2,
item 4); an atomic step is a kernel event, a wake of the blocked thread, or an environment effect,
and spawns no thread (burn-3 T1). -/
def SeqRunK (main : Nat) (x : RealRun) (k0 : O.K) (seq : List RunStep) (ks : List O.K) : Prop :=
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

/-- The trusted statement about one run (Doug D1578/D1580): sequential AArch64 on one real run
`x` of a single-threaded deployment, read from a launch kernel record grounded at the declared
footprint and synchronization locations (D2055). Trusted only for executions of the deployment,
through `Trust` (D1583). -/
def SeqAArch64 (main : Nat) (x : RealRun) : Prop :=
  SingleThread main x →
  ∃ k0 seq ks kf, LaunchK O tidOf main x k0 ∧ LaunchGround O D tidOf main x k0 ∧
    SeqRunK O real D tidOf main x k0 seq ks ∧
    (threadStates seq main).map userSide = (x.states main).map userSide ∧
    ks.getLast? = some kf ∧ O.Output kf = x.output

/-- The SECOND trusted premise (Doug D1585): every execution of the deployment is single-threaded.
A deployment fact, evidenced by the ledger (measurement, static census, seccomp). -/
abbrev ExecSingleThread (main : Nat) : Prop := ∀ x, D.Executes x → SingleThread main x

/-- THE trusted premise, in its hypothesis shape (Doug D1583): every execution of the deployment
(`D.Executes x`) satisfies `SeqAArch64`. End-to-end statements take `ExecSingleThread D main → Trust D main →
∀ x, D.Executes x → P x` (D1585). -/
abbrev Trust (main : Nat) : Prop := ∀ x, D.Executes x → SeqAArch64 O real D tidOf main x

end OSWitness.Deploy
end
