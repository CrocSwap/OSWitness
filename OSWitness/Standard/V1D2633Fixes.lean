/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutStop
public import OSWitness.Standard.V1RowPolicy
public import OSWitness.Standard.V1CutEnvironment

/-!
# D2633 (B) · exact proposed text for the contract fixes F1–F5 · UNSIGNED DRAFT

Doug D2633 approved F1–F5 in content (OSW-D2631.md c5313399). Each `…F` declaration below is
the exact proposed replacement for the signed declaration it names. Nothing consumes this
module. After Doug confirms the exact text, each one replaces its original in place (rule 9),
consumers are updated, and this module is deleted.

* F1 `KernelStepF` replaces `Deploy.KernelStep`.
* F2 `ReparkStep` (a pure stutter of a live blocked thread) is a new raw step. `SeqRunKF` replaces `Deploy.SeqRunK`. An independent kill
  is the terminal endpoint `Stop.via = .external` (V1CutStop) under F3, never a `WakeStep`.
* F3 `StopF`, `TerminalLaw`, `EndpointF`, `SeqAArch64F` and `TrustF` replace `Deploy.SeqAArch64`'s
  last conjunct `O.Output kf = x.output` with the observed ending of each history (a receipt
  relation `Ending`, never a function of the erased run) at the last raw boundary.
* F4 is a theorem, not a contract change. Under the deployed filter (`fourRows` hypothesis),
  number 128 (`restart_syscall`, including kernel-generated restarts that re-enter through SVC)
  is killed by seccomp and never reaches the all-memory row.
* F5 `StopF.cause` (`StopCause`, every terminal reason) and `NarrowF` replace
  `V1ProcessFrame.Stop` and `Narrow`.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.D2633
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open OSWitness.Standard.V1ProcessFrame
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-! ## F1 · syscall footprints only for a synchronous SVC entry -/

/-- The entry `pre → t` is a synchronous SVC. An IRQ, FIQ or SError entry leaves a stale ESR,
so its EC alone does not identify a call. Same test as `OSContract.Event`. -/
def SvcEntry (pre t : State) : Prop :=
  (entryOf pre t).kind = .sync ∧ (entryOf pre t).ec = 0x15#6

/-- Replaces `Deploy.KernelStep`. Only change: `svc` is `SvcEntry` (was `ec = 0x15` alone).
Interrupt effects stay admitted through `Changed`. -/
def KernelStepF (k k' : O.K) (st : RunStep) : Prop :=
  st.env = false ∧ ∃ reads writes sync spawns, st.kind = .atomic reads writes sync spawns ∧
  ∃ t, EntryStep real st.pre t ∧
    (O.Event st.pre t k (tidOf st.n) (.resume st.post (tidOf st.n) k') ∨
      (O.Event st.pre t k (tidOf st.n) (.block k') ∧ st.post = t)) ∧
    (∀ p, reads p ↔ (SvcEntry st.pre t ∧ BufPA st.pre
        (O.calls.readsOf (callNr (userSide t)) (callArgs (userSide t))) p) ∨ Changed st p) ∧
    (∀ p, writes p ↔ (SvcEntry st.pre t ∧ BufPA st.pre
        (O.calls.writesOf (callNr (userSide t)) (callArgs (userSide t))) p) ∨ Changed st p) ∧
    (∀ p, sync p ↔ SvcEntry st.pre t ∧ BufPA st.pre
        (O.calls.syncOf (callNr (userSide t)) (callArgs (userSide t))) p) ∧
    (∀ m, spawns = some m → tidOf m ∈ O.threads.threads k' ∧ tidOf m ∉ O.threads.threads k)

/-- F1 control: on an asynchronous entry the footprint is exactly the changed bytes, with no
synchronization set, whatever EC the stale ESR carries. -/
theorem KernelStepF.async {k k' : O.K} {st : RunStep} (h : KernelStepF O real tidOf k k' st) :
    ∃ reads writes sync spawns t, st.kind = .atomic reads writes sync spawns ∧
      EntryStep real st.pre t ∧ ((entryOf st.pre t).kind ≠ .sync →
        (∀ p, reads p ↔ Changed st p) ∧ (∀ p, writes p ↔ Changed st p) ∧ ∀ p, ¬ sync p) := by
  obtain ⟨_, r, w, y, sp, hk, t, he, _, hr, hw, hy, _⟩ := h
  refine ⟨r, w, y, sp, t, hk, he, fun hne => ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩⟩
  · rw [hr p]; simp [SvcEntry, hne]
  · rw [hw p]; simp [SvcEntry, hne]
  · rw [hy p]; simp [SvcEntry, hne]

/-- F1 negative control: the signed `KernelStep` puts the call's read set into the footprint of
any entry whose EC reads 0x15, including an IRQ with a stale ESR. -/
theorem kernelStep_staleEc {k k' : O.K} {st : RunStep} (h : KernelStep O real tidOf k k' st) :
    ∃ reads writes sync spawns t, st.kind = .atomic reads writes sync spawns ∧
      EntryStep real st.pre t ∧ ((entryOf st.pre t).ec = 0x15#6 →
        ∀ p, BufPA st.pre (O.calls.readsOf (callNr (userSide t)) (callArgs (userSide t))) p →
          reads p) := by
  obtain ⟨_, r, w, y, sp, hk, t, he, _, hr, _⟩ := h
  exact ⟨r, w, y, sp, t, hk, he, fun hec p hp => (hr p).2 (.inl ⟨hec, hp⟩)⟩

/-! ## F2 · repark as its own raw step -/

/-- A live, actually blocked thread is descheduled and parked again without returning to
EL0: a pure stutter of state and kernel record (V HOLD 3751). A repark that changes anything
(saved or hidden registers, rseq registration, mask, lock flags, pending signals, PE
configuration) has no row and stays out of scope until it has its own reviewed delta. -/
def ReparkStep (k k' : O.K) (st : RunStep) : Prop :=
  st.env = false ∧ ∃ reads writes sync, st.kind = .atomic reads writes sync none ∧
  st.pre.regs.PSTATE.EL ≠ 0#2 ∧ tidOf st.n ∈ O.threads.threads k ∧
  (∃ r, O.threads.saved k (tidOf st.n) = some r) ∧
  k' = k ∧ st.post = st.pre ∧ (∀ p, ¬ reads p) ∧ (∀ p, ¬ writes p) ∧ (∀ p, ¬ sync p)

/-- Replaces `Deploy.SeqRunK`. Changes: `KernelStepF` for `KernelStep`, and the `ReparkStep`
disjunct. -/
def SeqRunKF (main : Nat) (x : RealRun) (k0 : O.K) (seq : List RunStep) (ks : List O.K) : Prop :=
  ks.length = seq.length + 1 ∧ ks[0]? = some k0 ∧
  SCRun real (fun i st => ∃ k k', ks[i]? = some k ∧ ks[i + 1]? = some k' ∧
    (KernelStepF O real tidOf k k' st ∨ WakeStep O tidOf k k' st ∨
      EnvAtomicStep O D tidOf k k' st ∨ ReparkStep O tidOf k k' st)) x.init seq ∧
  StartsAt x.start seq ∧
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.n = main) ∧
  (∀ (i : Nat) (st : RunStep) (r w y : Nat → Prop) (sp : Option Nat), seq[i]? = some st →
    st.kind = .atomic r w y sp → sp = none) ∧
  (∀ (i : Nat) (st : RunStep) (k : O.K), seq[i]? = some st → st.kind = .cycle →
    ks[i]? = some k → ks[i + 1]? = some k) ∧
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.kind = .cycle →
    st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2)

/-- F2 control: a repark changes neither the kernel record nor the state. -/
theorem ReparkStep.stutter {k k' : O.K} {st : RunStep} (h : ReparkStep O tidOf k k' st) :
    k' = k ∧ st.post = st.pre := by
  obtain ⟨_, _, _, _, _, _, _, _, hk, hs, _⟩ := h
  exact ⟨hk, hs⟩

/-- F2: the raw view folds a repark as the existing stuttering own step (`V1CutStop.repark`). -/
theorem ReparkStep.own {k k' : O.K} {st : RunStep} (h : ReparkStep O tidOf k k' st) :
    OwnStep O real D (tidOf st.n) k st.pre k' st.post := by
  obtain ⟨_, _, _, _, _, hel, _, ⟨r, saved⟩, hk, hs, _⟩ := h
  rw [hk, hs]
  exact repark (D := D) (real := real) hel saved

/-! ## F3 and F5 · the terminal receipt, its cause and its output -/

/-- Why the process ended, as the deployment's receipt records it (for Linux, exit status,
signal and SIGSYS `si_code`). Covers every terminal reason, not only the three narrowed ones. -/
inductive StopCause where
  | exitCall
  | seccompKill
  | externalKill
  | fatalSignal

def StopCause.ofEnd : Call.EndCause → StopCause
  | .exitCall => .exitCall
  | .seccompKill => .seccompKill
  | .externalKill => .externalKill

/-- Replaces `V1ProcessFrame.Stop` (F3, F5). Adds the recorded cause and the exact terminal
writes per output stream. The receipt is the observed ending of one history (`Ending` in
`TrustF`), never chosen inside an existential. Its fidelity is premise evidence. -/
structure StopF extends Stop where
  cause : StopCause
  termOut : List (BitVec 8) × List (BitVec 8)

/-- The recorded cause agrees with the stop for every reason. -/
def CauseOK (k : O.K) (tid : O.Tid) (z : StopF) : Prop :=
  match z.cause with
  | .exitCall => (∃ t, z.via = .entry t) ∧ ∃ code, z.reason = .exited code
  | .seccompKill => ∃ t, z.via = .entry t ∧ SvcEntry z.pre t ∧
      O.SvcEvent (userSide t) k tid (.terminal z.reason) ∧
      (O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killThread ∨
       O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killProcess)
  | .externalKill => ∃ sig, O.exits.externalKill k sig ∧ z.reason = O.killedBy sig
  | .fatalSignal => ∃ sig core, z.reason = .killed sig core

/-- F3 terminal law. Output is exactly the last kernel state's output followed by the
recorded terminal writes per stream. Memory writes lie in the OS terminal footprint `termFP`
(for Linux the `clear_child_tid` word and robust-list entries; a contract field after
migration). The cause agrees with the stop. -/
def TerminalLaw (termFP : O.K → O.Tid → Nat → Prop) (k : O.K) (tid : O.Tid) (z : StopF) :
    Prop :=
  z.output = ((O.Output k).1 ++ z.termOut.1, (O.Output k).2 ++ z.termOut.2) ∧
  (∀ p, z.writes p → termFP k tid p) ∧ CauseOK O k tid z

/-- The end of a run: no stop, or the preselected stop with the existing `Endpoint` facts
(boundary, `Stop.cause`, frame, observed output) and `TerminalLaw`. -/
def EndpointF (termFP : O.K → O.Tid → Nat → Prop) (tid : O.Tid) (k : O.K) (s : State)
    (x : RealRun) : Option StopF → Prop
  | none => O.Output k = x.output
  | some z => Endpoint O real tid (fun _ _ _ => True) k s x (some z.toStop) ∧
      TerminalLaw O termFP k tid z

/-- Replaces `Deploy.SeqAArch64`. Changes: `SeqRunKF`, and the final conjunct
`O.Output kf = x.output` becomes `EndpointF` at the last raw boundary (start registers with
`x.init` at boundary zero, so empty and environment-only runs and trailing environment
steps are covered) for the observed ending `z` of this history. `z` is a parameter, not a
function of `x`. A live prefix and an independent kill with no output can erase to the same
`RealRun`, so the ending is never recomputed from `x` (V 2657). -/
def SeqAArch64F (termFP : O.K → O.Tid → Nat → Prop) (z : Option StopF)
    (main : Nat) (x : RealRun) : Prop :=
  SingleThread main x →
  ∃ k0 seq ks kf, LaunchK O tidOf main x k0 ∧ LaunchGround O D tidOf main x k0 ∧
    SeqRunKF O real D tidOf main x k0 seq ks ∧
    (threadStates seq main).map userSide = (x.states main).map userSide ∧
    ks.getLast? = some kf ∧
    ∃ s0 sEnd, x.start main = some s0 ∧
      cutBoundary { s0 with mem := x.init } seq seq.length = some sEnd ∧
      EndpointF O real termFP (tidOf main) kf sEnd x z

/-- Replaces `Deploy.Trust`. `Ending x z` is the deployment's receipt relation, fixed before any
witness: `z` is an actual observed ending of execution `x` (a relation, so two histories that
erase to the same `x` keep their own endings). Every receipt is covered. -/
abbrev TrustF (termFP : O.K → O.Tid → Nat → Prop) (Ending : RealRun → Option StopF → Prop)
    (main : Nat) : Prop :=
  ∀ x, D.Executes x → ∀ z, Ending x z → SeqAArch64F O real D tidOf termFP z main x

/-- Deployment obligation beside `TrustF` (V 8177): every execution has an observed ending,
`none` for a live history included. Without it an empty `Ending` makes `TrustF` vacuous.
Consumers take `EndingCovers` together with `TrustF`. Its evidence is the deployment's
receipt source, fixed before any witness. -/
def EndingCovers (Ending : RealRun → Option StopF → Prop) : Prop :=
  ∀ x, D.Executes x → ∃ z, Ending x z

/-- F3: with no terminal stop the new conclusion is the old one. -/
theorem endpointF_none {termFP : O.K → O.Tid → Nat → Prop} {tid : O.Tid} {k : O.K}
    {s : State} {x : RealRun} :
    EndpointF O real termFP tid k s x none ↔ O.Output k = x.output :=
  Iff.rfl

/-- F3 control: the observed output is the prefix output plus exactly the recorded terminal
writes. Dropped final writes or invented output fail. -/
theorem EndpointF.output {termFP : O.K → O.Tid → Nat → Prop} {tid : O.Tid} {k : O.K}
    {s : State} {x : RealRun} {z : StopF} (h : EndpointF O real termFP tid k s x (some z)) :
    x.output = ((O.Output k).1 ++ z.termOut.1, (O.Output k).2 ++ z.termOut.2) := by
  obtain ⟨e, law, _⟩ := h
  rw [← e.2.2.2.2]
  exact law

/-- F3 control: every terminal memory write lies in the OS terminal footprint, and memory
outside the recorded writes is unchanged. -/
theorem EndpointF.frame {termFP : O.K → O.Tid → Nat → Prop} {tid : O.Tid} {k : O.K}
    {s : State} {x : RealRun} {z : StopF} (h : EndpointF O real termFP tid k s x (some z)) :
    (∀ p, z.writes p → termFP k tid p) ∧ ∀ a, ¬ z.writes a → z.finalMem[a]? = z.pre.mem[a]? :=
  ⟨h.2.2.1, h.1.2.2.2.1⟩

/-! ## F4 · `restart_syscall` cannot reach its row under the deployed filter -/

variable {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {prog : List Nat}

/-- F4: with the deployed singleton filter (the `fourRows` hypothesis), seccomp kills number 128
in both modes. A kernel-generated restart re-enters through SVC with X8 = 128, so it is
covered as well. -/
theorem restartKilled
    (only : ∀ n : Nat, n < 2^32 → ∀ args, fa [prog] n args ≠ .killProcess →
      n ∈ ([94, 64, 98, 22] : List Nat))
    (k : LinuxK) (installed : k.seccompFilters = [prog]) (args : Fin 6 → BitVec 64) :
    linuxSeccomp fa k nrRestartSyscall args = .killThread ∨
      linuxSeccomp fa k nrRestartSyscall args = .killProcess := by
  cases mode : k.seccompStrict with
  | true =>
    left
    simp only [linuxSeccomp, mode, ↓reduceIte]
    simp [seccompStrictAllowed, nrRestartSyscall, nrRead, nrWrite, nrExit, nrRtSigreturn]
  | false =>
    right
    simp only [linuxSeccomp, installed, mode, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil]
    by_cases h : fa [prog] nrRestartSyscall args = .killProcess
    · exact h
    · exact absurd (only nrRestartSyscall (by decide) args h) (by decide)

/-- F4: an SVC whose number is 128 ends the run with SIGSYS. It never dispatches to the
all-memory row. -/
theorem restartTerminal
    (only : ∀ n : Nat, n < 2^32 → ∀ args, fa [prog] n args ≠ .killProcess →
      n ∈ ([94, 64, 98, 22] : List Nat))
    (vvar vdso : VA) (k : LinuxK) (u : UserSide) (tid : Nat) (o : EventOutcome LinuxK Nat)
    (installed : k.seccompFilters = [prog]) (nr : callNr u = nrRestartSyscall)
    (h : (linuxOS vvar vdso fa).SvcEvent u k tid o) :
    o = .terminal (.killed (linuxOS vvar vdso fa).calls.sigsys true) := by
  have eq := restartKilled only k installed (callArgs u)
  rw [← nr] at eq
  change (linuxOS vvar vdso fa).calls.seccomp k (callNr u) (callArgs u) = _ ∨
    (linuxOS vvar vdso fa).calls.seccomp k (callNr u) (callArgs u) = _ at eq
  unfold OSContract.SvcEvent at h
  rcases eq with eq | eq <;> rw [eq] at h <;> exact h

/-! ## F5 · seccomp-kill attribution needs the recorded cause -/

/-- Replaces `V1ProcessFrame.Narrow`. Each branch needs the recorded cause. The seccomp
branch also needs the entry of this stop, a synchronous SVC and the actual `SvcEvent` with
the observed reason. A matching seccomp decision alone no longer attributes the stop. -/
def NarrowF (O : OSContract) (k : O.K) (tid : O.Tid) (z : StopF) (t : State) :
    Call.EndCause → Prop
  | .exitCall => z.cause = .exitCall ∧ ∃ code, z.reason = .exited code
  | .seccompKill => z.cause = .seccompKill ∧ z.via = .entry t ∧ SvcEntry z.pre t ∧
      O.SvcEvent (userSide t) k tid (.terminal z.reason) ∧
      (O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killThread ∨
       O.calls.seccomp k (callNr (userSide t)) (callArgs (userSide t)) = .killProcess)
  | .externalKill => z.cause = .externalKill ∧
      ∃ sig, O.exits.externalKill k sig ∧ z.reason = O.killedBy sig

theorem NarrowF.cause {k : O.K} {tid : O.Tid} {z : StopF} {t : State} :
    ∀ {c : Call.EndCause}, NarrowF O k tid z t c → z.cause = StopCause.ofEnd c
  | .exitCall, h => h.1
  | .seccompKill, h => h.1
  | .externalKill, h => h.1

theorem StopCause.ofEnd_inj : ∀ {c c' : Call.EndCause}, StopCause.ofEnd c = StopCause.ofEnd c' → c = c'
  | .exitCall, .exitCall, _ => rfl
  | .seccompKill, .seccompKill, _ => rfl
  | .externalKill, .externalKill, _ => rfl

/-- F5 control: one stop has at most one narrowed cause. A concurrent external kill and a
seccomp decision on the same stop cannot both be attributed. -/
theorem NarrowF.unique {k : O.K} {tid : O.Tid} {z : StopF} {t : State} {c c' : Call.EndCause}
    (h : NarrowF O k tid z t c) (h' : NarrowF O k tid z t c') : c = c' :=
  StopCause.ofEnd_inj ((NarrowF.cause O h).symm.trans (NarrowF.cause O h'))

/-- `NarrowF` refines the signed `Narrow`, so `Endpoint.call` still applies. -/
theorem NarrowF.narrow {k : O.K} {tid : O.Tid} {z : StopF} {t : State} :
    ∀ {c : Call.EndCause}, NarrowF O k tid z t c → Narrow O k z.toStop t c
  | .exitCall, h => h.2
  | .seccompKill, h => ⟨h.2.2.1.1, h.2.2.1.2, h.2.2.2.2⟩
  | .externalKill, h => h.2

end OSWitness.Standard.D2633
end
