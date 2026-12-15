/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface
public import OSWitness.Machine.MultiCore
public import OSWitness.Contract.Laws
/-!
# The sequential premise (Doug D1578/D1580). The ONE trusted premise.

`SeqAArch64 O real D tidOf main x` is stated about one real run `x` of a SINGLE-THREADED deployment
(`SingleThread`: no kernel event ever adds a thread; a deployment that tries to create one exits).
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

/-- A kernel event as one atomic step of thread `st.n`, from kernel state `k` to `k'`. -/
def KernelStep (k k' : O.K) (st : RunStep) : Prop :=
  st.env = false ∧ ∃ reads writes sync spawns, st.kind = .atomic reads writes sync spawns ∧
  ∃ t, EntryStep real st.pre t ∧
    (O.Event st.pre t k (tidOf st.n) (.resume st.post (tidOf st.n) k') ∨
      (O.Event st.pre t k (tidOf st.n) (.block k') ∧ st.post = t)) ∧
    let svc := (entryOf st.pre t).ec = 0x15#6
    let nr := callNr (userSide t)
    let args := callArgs (userSide t)
    (∀ p, reads p ↔ (svc ∧ BufPA st.pre (O.calls.readsOf nr args) p) ∨ Changed st p) ∧
    (∀ p, writes p ↔ (svc ∧ BufPA st.pre (O.calls.writesOf nr args) p) ∨ Changed st p) ∧
    (∀ p, sync p ↔ svc ∧ BufPA st.pre (O.calls.syncOf nr args) p) ∧
    (∀ m, spawns = some m → tidOf m ∈ O.threads.threads k' ∧ tidOf m ∉ O.threads.threads k)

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
    (∀ p, reads p ↔ Changed st p) ∧ (∀ p, writes p ↔ Changed st p) ∧ (∀ p, ¬ sync p)

/-- The launch kernel state of `x`'s main thread. -/
def LaunchK (main : Nat) (x : RealRun) (k0 : O.K) : Prop :=
  ∃ s, x.start main = some s ∧ O.launch.init s k0 (tidOf main)

/-- The kernel state after an event, if the thread goes on (resumes or parks). -/
def outK : EventOutcome O.K O.Tid → Option O.K
  | .resume _ _ k' => some k'
  | .block k' => some k'
  | .terminal _ => none

/-- D1578: the deployment is single-threaded. No kernel event adds a thread: every thread after
an event was there before it. (A thread-creating clone/clone3 is never done; if one is attempted
the program exits, a `terminal` outcome.) -/
def SingleThread : Prop :=
  ∀ (s t : State) (k k' : O.K) (tid : O.Tid) (o : EventOutcome O.K O.Tid),
    EntryStep real s t → O.Event s t k tid o → outK O o = some k' →
    ∀ tid', tid' ∈ O.threads.threads k' → tid' ∈ O.threads.threads k

/-- A sequential run of thread `main` with the kernel state threaded through it (`ks[i]` before step
`i`): every step is `main`'s; a cycle is a whole Sail cycle and keeps the kernel state; an atomic
step is a kernel event or an environment effect. -/
def SeqRunK (main : Nat) (x : RealRun) (k0 : O.K) (seq : List RunStep) (ks : List O.K) : Prop :=
  ks.length = seq.length + 1 ∧ ks[0]? = some k0 ∧
  SCRun real (fun i st => ∃ k k', ks[i]? = some k ∧ ks[i + 1]? = some k' ∧
    (KernelStep O real tidOf k k' st ∨ EnvAtomicStep O D tidOf k k' st)) x.init seq ∧
  StartsAt x.start seq ∧
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.n = main) ∧
  (∀ (i : Nat) (st : RunStep) (k : O.K), seq[i]? = some st → st.kind = .cycle →
    ks[i]? = some k → ks[i + 1]? = some k)

/-- THE trusted premise (Doug D1578/D1580): sequential AArch64 on one real run `x` of a
single-threaded deployment. -/
def SeqAArch64 (main : Nat) (x : RealRun) : Prop :=
  SingleThread O real →
  ∃ k0 seq ks kf, LaunchK O tidOf main x k0 ∧ SeqRunK O real D tidOf main x k0 seq ks ∧
    (threadStates seq main).map userSide = (x.states main).map userSide ∧
    ks.getLast? = some kf ∧ O.Output kf = x.output

end OSWitness.Deploy
end
