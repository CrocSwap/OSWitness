/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
public import OSWitness.Standard.Statements
/-!
# v2 DRAFT: the multi-threaded DRF-SC premise (NOT trusted, NOT spine)

Kept from D1555..D1574 and the DRF-SC probe drafts (5a, 5b, 5c, G1) for a later multi-threaded
version. Nothing here is assumed: the trusted premise is `Deploy.SeqAArch64` (single-threaded,
Doug D1578/D1580). Ledger text: `Drafts/DrfSc.premise.tsv`.
-/
@[expose] public noncomputable section
namespace OSWitness.Drafts
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

/-- A race (boss D1555 directive: adjacency): two ADJACENT steps of different agents make
conflicting accesses (same PA byte, at least one write) that are not both synchronizing. Kernel
events and environment effects are atomic steps, so accesses they separate are never adjacent.
A-F7d: a conflict between the environment agent and a program thread on a byte `exempt` names at
the environment step (kernel-written, user-read-only regions: vvar/time page, rseq kernel fields)
is not a race. -/
def Race (exempt : Nat → Nat → Prop) (seq : List RunStep) : Prop :=
  ∃ (i : Nat) (a b : RunStep) (p : Nat), seq[i]? = some a ∧ seq[i + 1]? = some b ∧
    a.agent ≠ b.agent ∧
    (a.writes p ∧ (b.reads p ∨ b.writes p) ∨ b.writes p ∧ a.reads p) ∧
    ¬ (a.syncAt p ∧ b.syncAt p) ∧
    ¬ ((a.env = true ∧ exempt i p) ∨ (b.env = true ∧ exempt (i + 1) p))

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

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

/- The per-thread view of the v2 draft, moved here from `Standard/Statements` when the v1 spine
obligation took the `SeqViewV1` shape (D1678). -/
/-- Peer writes and named environment effects, any number of them (thread `tid`'s rely). -/
inductive RelyStar (tid : O.Tid) : O.K → UserSide → O.K → UserSide → Prop
  | refl {k u} : RelyStar tid k u k u
  | peer {k u u' k'' u''} : O.PeerWrite k tid u u' → RelyStar tid k u' k'' u'' →
      RelyStar tid k u k'' u''
  | env {k u k' u' k'' u''} : D.envEffects k tid u k' u' → RelyStar tid k' u' k'' u'' →
      RelyStar tid k u k'' u''

/-- Thread `n`'s view of `x`: along a kernel-state sequence, each of its consecutive states is a
cycle plus rely, or one of its kernel events. -/
def ThreadView (x : RealRun) (n : Nat) : Prop :=
  ∃ ks : List O.K, ks.length = (x.states n).length ∧
    ∀ i s s' k k', (x.states n)[i]? = some s → (x.states n)[i + 1]? = some s' →
      ks[i]? = some k → ks[i + 1]? = some k' →
      (∃ s'', SailCycleV42 real s s'' ∧ RelyStar O D (tidOf n) k (userSide s'') k' (userSide s')) ∨
      (∃ t, EntryStep real s t ∧ O.Event s t k (tidOf n) (.resume s' (tidOf n) k'))

-- TODO(V5'-witness, Phase B, Standard lane): `Deploy.runGuarantees_of_stacks` is the two-thread
-- witness conditional on stack-only program hypotheses. Discharging them for a concrete two-thread
-- Sail program is required before any proof of `PerThreadViewSound` is accepted. Since D2476 its
-- footprint is tag-closed (`InBuffersT [stack tid]`, stacks disjoint up to top-byte aliases): the
-- witness must use that footprint, with stacks that differ below bit 56.
def PerThreadViewSound (main : Nat) : Prop :=
  ∀ x : RealRun, ∀ g : GhostPlan O, DrfScAArch64 O real D tidOf g main x →
    RunGuarantees O real D tidOf g main x →
    ∀ n, ThreadView O real D tidOf x n

end OSWitness.Drafts
end
