/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface
public import OSWitness.Machine.MultiCore
public import OSWitness.Contract.Laws
/-!
# The DRF-SC premise (DESIGN §13 A-F7b, Doug D1555; A-F7e, D1573). The ONE trusted premise.

Synchronizing accesses are the LDAR/STLR family only (`isSyncAccess`; A-F7e): the route of Watt et
al. (PLDI 2020) covers exactly these. Exclusives and LSE atomics count as plain data accesses.

`DrfScAArch64 O real D tidOf main x` is stated about one real run `x` of the deployment. The trust
is that the real GB10 hardware makes it true for every run (there is no "allowed executions"
field). Ledger: `Linux/Ledger/premises.tsv`.

Hypothesis: every SC run from `x`'s initial memory and thread starts, with kernel events and
environment effects as atomic steps, is race-free. Conclusion: one such SC run reproduces each
thread's state sequence and the observable output of `x`.

A kernel event is an atomic step of the thread that took it: an `EntryStep` and an `Event` that
resumes the same thread or parks it. Its footprint is the PA image, at the entry state, of the
call's declared read/write/sync buffers, plus every byte the event changed. An environment effect
is an atomic step with the deployment's `envEffects`; its footprint is the bytes it changed.
At a cycle the kernel state changes only by the thread's A-F7c ghost declare/retire steps, chosen by the signer's
ghost plan `g` (burn-3 V5', D1570). An environment step's conflicts count only where it changes
user-visible content outside the kernel-written regions (A-F7d, burn-3 W1, D1570).
TODO(C6): events that switch to another thread are split at the switch (Phase B).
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

/-- An environment step changes the user-visible content (`space.content`: resident or stored)
of a byte that maps to PA `p` after it (burn-3 W1). -/
def ContentWrite (k k' : O.K) (st : RunStep) (p : Nat) : Prop :=
  ∃ va e, userMap st.post va = some e ∧ e.pa = p ∧
    O.space.content k' (userSide st.post) va ≠ O.space.content k (userSide st.pre) va

/-- A-F7d: the bytes where conflicts between the environment agent and the program are not races,
at position `i`:
* the PA images (through the mappings at the step) of the kernel-written, user-read-only regions:
  `provided.kernelRegions` (vvar/time page) and every thread's rseq kernel fields. Their
  correctness rests on C5 and the rseq clauses, not on DRF-SC;
* (burn-3 W1) every byte where the environment step does not change user-visible content: a
  content-preserving step (migration, compaction, THP collapse, KSM) re-homes a page without a
  data write. Content changes (`LazyZero`) still count. -/
def EnvExempt (seq : List RunStep) (ks : List O.K) (i p : Nat) : Prop :=
  ∃ st k, seq[i]? = some st ∧ ks[i]? = some k ∧
    (BufPA st.pre (O.provided.kernelRegions k) p ∨
      (∃ tid r, O.threads.rseq k tid = some r ∧ BufPA st.pre r.kernelFields p) ∨
      ∃ k', ks[i + 1]? = some k' ∧ ¬ ContentWrite O k k' st p)

/-- burn-3 V5': the signer's ghost plan. At each cycle, the A-F7c ghost declare/retire steps are
`g` of the run so far (including that cycle) and the kernel state before it. Ghost choices are
angelic (the signer's) and shared by the premise and the guarantees. Ghost state is not observed
by the hardware: ghost steps keep everything but footprints, `syncLocs` and `declaredBy`
(`SameButSync`). -/
abbrev GhostPlan := List RunStep → O.K → O.K

/-- An SC run with the kernel state threaded through its atomic steps (`ks[i]` before step `i`). -/
def SCRunK (g : GhostPlan O) (x : RealRun) (k0 : O.K) (seq : List RunStep) (ks : List O.K) :
    Prop :=
  ks.length = seq.length + 1 ∧ ks[0]? = some k0 ∧
  SCRun real (fun i st => ∃ k k', ks[i]? = some k ∧ ks[i + 1]? = some k' ∧
    (KernelStep O real tidOf k k' st ∨ EnvAtomicStep O D tidOf k k' st)) x.init seq ∧
  StartsAt x.start seq ∧
  (∀ (i : Nat) (st : RunStep) (k k' : O.K), seq[i]? = some st → st.kind = .cycle →
    ks[i]? = some k → ks[i + 1]? = some k' →
      k' = g (seq.take (i + 1)) k ∧ O.GhostStar (tidOf st.n) k k')

/-- DRAFT G1 (burn-3 final pass): a well-formed ghost plan. At every cycle, the plan's ghost step
is ghost declare/retire steps of that cycle's thread. -/
def GhostPlanOK (g : GhostPlan O) : Prop :=
  ∀ (pre : List RunStep) (k : O.K) (st : RunStep), pre.getLast? = some st → st.kind = .cycle →
    O.GhostStar (tidOf st.n) k (g pre k)

/-- The launch kernel state of `x`'s main thread. -/
def LaunchK (main : Nat) (x : RealRun) (k0 : O.K) : Prop :=
  ∃ s, x.start main = some s ∧ O.launch.init s k0 (tidOf main)

/-- THE trusted premise (D1555): DRF-SC for AArch64 on one real run `x` of the deployment. -/
def DrfScAArch64 (g : GhostPlan O) (main : Nat) (x : RealRun) : Prop :=
  GhostPlanOK O tidOf g →
  (∀ k0 seq ks, LaunchK O tidOf main x k0 → SCRunK O real D tidOf g x k0 seq ks →
    ¬ Race (EnvExempt O seq ks) seq) →
  ∃ k0 seq ks kf, LaunchK O tidOf main x k0 ∧ SCRunK O real D tidOf g x k0 seq ks ∧
    (∀ n, (threadStates seq n).map userSide = (x.states n).map userSide) ∧ ks.getLast? = some kf ∧ O.Output kf = x.output

/-- A-F7 guarantees at the configurations the runs reach (burn-3 V5). Every SC run from `x`'s start
under the signer's ghost plan `g` meets them: each cycle meets its thread's `CycleGuarantee` at the kernel state of that point. Each
SVC kernel step meets `CallGuarantee` at the kernel state after it. -/
def RunGuarantees (g : GhostPlan O) (main : Nat) (x : RealRun) : Prop :=
  ∀ k0 seq ks, LaunchK O tidOf main x k0 → SCRunK O real D tidOf g x k0 seq ks →
    ∀ (i : Nat) (st : RunStep) (k k' : O.K), seq[i]? = some st → ks[i]? = some k →
      ks[i + 1]? = some k' →
      (st.kind = .cycle → O.CycleGuarantee k (tidOf st.n) st.pre st.post) ∧
      (KernelStep O real tidOf k k' st → ∀ t, EntryStep real st.pre t →
        (entryOf st.pre t).ec = 0x15#6 →
        O.CallGuarantee k' (tidOf st.n) (callNr (userSide t)) (callArgs (userSide t)))

end OSWitness.Deploy
end
