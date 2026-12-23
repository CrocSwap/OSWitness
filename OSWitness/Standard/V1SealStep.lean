/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SealLink

/-! D2660/D2667 · the seal path as a transition system. Statements here; `toReceipts` and
`readsLatest_of_planned` are proved in V1ToReceipts.lean. The goal is to remove the
execution object from the hypotheses. The seal path becomes a transition system over
`(LinuxK, State)`. The card quantifies over its finite paths from every X state, and per-step
adequacy premises about the real machine replace the receipt rows. `ToReceipts` gives
`StructInputs` only: `LinkInputs` still needs its hardware fields.

1. `SealStep`: one step of the main thread. Either a user cycle (its Sail step, its hardware
   cycle label with the memory events, EL0 to EL0, record kept), or one atomic action under the
   F1-F5 laws: `KernelStep`, `WakeStep`, `EnvAtomicStep` (a named environment effect, or an
   interrupt becomes pending and nothing else changes) or `ReparkStep`, with no spawn.
2. `Path`: finite paths of `SealStep` with their records and labels. `CardForm` is the card's
   shape: from every `X k₀ s₀`, along every path, the conclusion at every entry state. That is
   safety at prefix endpoints only: no continuation, window or output claim.
3. `RealSys` and `Adequate`: the real machine's observed steps from a state, and the per-step
   premises, six separate fields: shape with the replay label, pointwise HwISAC, the Sail step
   (asserted on its own), reads return the latest write (`ReadsLatest`, reads only), a kernel
   step meets its contract, and the observed source is the step's own. `PlannedMemEquiv` states the planned route from SealC2At, walk-write
   coverage and range to `ReadsLatest` (IW `exec_val_ttw`).
4. `ToReceipts`: paths to today's receipt form, one direction, so `structLink`/`sealLink` are
   reused unchanged. The converse is dropped (r2, V 9868).
5. `ExecutesPaths`: `D.Executes` stays a field (21 uses). One premise identifies it with the
   real paths from X states, and this replaces `Covers`. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.SealStep
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open OSWitness.Standard.V1ProcessFrame OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Standard.SealLink
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
  (real : Type) [SailReal real] (D : DeploymentConstraints (linuxOS vvar vdso fa))
  (tidOf : Nat → Nat) (main : Nat)

/-! ## 1. The step relation -/

/-- A user cycle of `main`, labelled by its hardware cycle `c` (`Label`: `st.pre = c.start`, the
post state with the replayed writes of `c`'s memory events). -/
def UserCycle (st : RunStep) (c : CycleObs) : Prop :=
  st.n = main ∧ st.kind = .cycle ∧ st.env = false ∧ Label st (some c) ∧
    SailCycleV42 real st.pre st.post ∧
    st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2

/-- An atomic action of `main` under F1-F5, spawning nothing. -/
def AtomicAction (k k' : LinuxK) (st : RunStep) : Prop :=
  st.n = main ∧
    (KernelStep (linuxOS vvar vdso fa) real tidOf k k' st ∨
      WakeStep (linuxOS vvar vdso fa) tidOf k k' st ∨
      EnvAtomicStep (linuxOS vvar vdso fa) D tidOf k k' st ∨
      ReparkStep (linuxOS vvar vdso fa) tidOf k k' st) ∧
    ∀ r w y sp, st.kind = .atomic r w y sp → sp = none

/-- **(1)** One step from record `k` at `st.pre` to record `k'` at `st.post`, with its label. -/
def SealStep (k : LinuxK) (st : RunStep) (o : Option CycleObs) (k' : LinuxK) : Prop :=
  (∃ c, o = some c ∧ UserCycle real main st c ∧ k' = k) ∨
    (o = none ∧ AtomicAction vvar vdso fa real D tidOf main k k' st)

/-! ## 2. Paths and the card form -/

/-- Finite paths over any step relation `R`, from `(k, s)` to `(kf, sf)`, with raw actions,
the records before each action and at the end, and the labels. -/
inductive PathOf {L : Type} (R : LinuxK → RunStep → L → LinuxK → Prop) :
    LinuxK → State → List RunStep → List LinuxK → List L → LinuxK → State → Prop
  | nil (k : LinuxK) (s : State) : PathOf R k s [] [k] [] k s
  | cons {k k' kf : LinuxK} {s sf : State} {st : RunStep} {o : L}
      {rest : List RunStep} {ks : List LinuxK} {os : List L} :
      st.pre = s → R k st o k' → PathOf R k' st.post rest ks os kf sf →
      PathOf R k s (st :: rest) (k :: ks) (o :: os) kf sf

/-- **(2)** The model paths. -/
abbrev Path := PathOf (SealStep vvar vdso fa real D tidOf main)

/-- **(2)** The card form: from every X state, along every model path, the conclusion holds at
every entry state (e.g. each `lessThanBit` entry). No execution object. -/
def CardForm (X : LinuxK → State → Prop) (Entry : State → Prop)
    (Concl : LinuxK → State → Prop) : Prop :=
  ∀ k₀ s₀, X k₀ s₀ → ∀ seq ks os kf sf,
    Path vvar vdso fa real D tidOf main k₀ s₀ seq ks os kf sf → Entry sf → Concl kf sf

/-! ## 3. The real machine and per-step adequacy -/

/-- The real machine: its observed steps of the main thread from a record and state. A step's
label is its hardware cycle observation (for a user cycle) and its OBSERVED source: `.user`, the
actual entry state `t` of a kernel event, the actual saved and restored registers of a wake, an
environment step or a repark (r3, D2667). -/
structure RealSys where
  step : LinuxK → RunStep → Option CycleObs × Source → LinuxK → Prop

/-- The real paths. -/
abbrev RealPath (M : RealSys) := PathOf M.step

/-- Each READ of a hardware cycle returns the latest write in the current memory: every observed
read byte is the Sail value from the cycle's start memory (`c.start.mem = c.trace.mem`). The
trace is single-threaded. Writes are not constrained: the bridge uses the Sail value of a
write whatever `obs` says (IW `Trace.evOfT`, `ExecIface.obs_eq_replay_seq`; V 4991). Fetches
and table-walk reads are not in `bytesOfLog` (classified byte accesses only). -/
def ReadsLatest (c : CycleObs) : Prop :=
  c.trace.singleThreaded ∧
    ∀ i, (Thread.bytesOfLog Thread.armCls c.trace.log c.trace.mem 0 0)[i].isWrite = false →
      c.trace.obs i = (Thread.bytesOfLog Thread.armCls c.trace.log c.trace.mem 0 0)[i].val

/-- HwISAC at one cycle (the pointwise form of `SealHwISAC`). -/
def PointwiseHwISAC (c : CycleObs) : Prop :=
  ∃ m' : Mem, HwISA (IsaWitness.Std.Cycle.machineTop real) c.trace (resetSeeV42 c.pre) m' ∧
    withMem c.post.mem
      (IsaWitness.Std.Cycle.machineTop real {resetSeeV42 c.pre with mem := m'}) = .ok () c.post

/-- `Adequate.shape` as a named premise (D2672 ledger). -/
def AdequateShape (M : RealSys) : Prop :=
  ∀ k st c src k', M.step k st (some c, src) k' →
    st.n = main ∧ st.kind = .cycle ∧ st.env = false ∧ Label st (some c) ∧
      st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2 ∧ k' = k

/-- `Adequate.isa` as a named premise (D2672 ledger). -/
def AdequateIsa (M : RealSys) : Prop :=
  ∀ k st c src k', M.step k st (some c, src) k' → PointwiseHwISAC real c

/-- `Adequate.sail` as a named premise (D2672 ledger). -/
def AdequateSail (M : RealSys) : Prop :=
  ∀ k st c src k', M.step k st (some c, src) k' → SailCycleV42 real st.pre st.post

/-- `Adequate.kernel` as a named premise (D2672 ledger). -/
def AdequateKernel (M : RealSys) : Prop :=
  ∀ k st src k', M.step k st (none, src) k' → AtomicAction vvar vdso fa real D tidOf main k k' st

/-- `Adequate.obs` as a named premise (D2672 ledger): the observed source is a label exactly for
a user cycle, and meets its local law: the observed entry state is the kernel event's, the
observed registers are the wake's. -/
def AdequateObs (M : RealSys) : Prop :=
  ∀ k st o src k', M.step k st (o, src) k' →
    (o.isSome ↔ src = .user) ∧ Local vvar vdso fa real D tidOf k k' st src

/-- **(3)** Per-step adequacy, local to one observed step, six separate premises. `shape`: the
step's thread, kind, EL0 to EL0, the record kept, and the replay `Label` of its observed cycle.
`isa`: pointwise HwISAC. `sail`: the Sail step `SailCycleV42` itself, asserted on its own (not
derived from `isa` or `mem`; V 9868 (3)). `mem`: `ReadsLatest`, reads only. `kernel`: an atomic
step meets its contract. `obs`: the observed source is the step's own (entry state, wake
registers). Coverage is not here. `ExecutesPaths` is the whole-run adapter, and it is erased
(runs only): it cannot establish truthful coverage of the physical steps, which stays external. -/
structure Adequate (M : RealSys) : Prop where
  shape : AdequateShape main M
  isa : AdequateIsa real M
  sail : AdequateSail real M
  mem : ∀ k st c src k', M.step k st (some c, src) k' → ReadsLatest c
  kernel : AdequateKernel vvar vdso fa real D tidOf main M
  obs : AdequateObs vvar vdso fa real D tidOf M

/-- Adequacy makes every real path a model path. -/
def RealIsModel (M : RealSys) : Prop :=
  Adequate vvar vdso fa real D tidOf main M → ∀ k s seq ks os kf sf,
    RealPath M k s seq ks os kf sf →
      Path vvar vdso fa real D tidOf main k s seq ks (os.map Prod.fst) kf sf

/-- The C2 hypothesis of `PlannedMemEquiv` (ledger label RealC2, D2672): C2 conformance of the
traces of EVERY observed real cycle. -/
def RealC2 (M : RealSys) (C : ChipMemConfig) : Prop :=
  Conformance.ConformsTraceV2 C
    (fun tr => ∃ k st c src k', M.step k st (some c, src) k' ∧ tr = toIface c.trace)

/-- The trace-shape hypothesis of `PlannedMemEquiv` (ledger label RealTraceShape, D2672): on
EVERY observed real cycle, single-threaded, walk-write separated, in range. -/
def RealTraceShape (M : RealSys) : Prop :=
  ∀ k st c src k', M.step k st (some c, src) k' →
    c.trace.singleThreaded ∧ Thread.CoveredTTW Thread.armCls c.trace.log ∧
      (∀ e ∈ c.trace.log, Thread.InRange e)

/-- The planned memory equivalence: on the real cycles, C2 conformance, walk-write coverage and
range give `ReadsLatest` (O-B3b, then IW `exec_val_ttw` per log). The converse is not
claimed. -/
def PlannedMemEquiv (M : RealSys) (C : ChipMemConfig) : Prop :=
  RealC2 M C → RealTraceShape M →
    ∀ k st c src k', M.step k st (some c, src) k' → ReadsLatest c

/-! ## 4. Equivalence with the receipt form -/

/-- The run of a path from `s₀` (main thread only), with the output of its last record. -/
def runOf (s₀ : State) (seq : List RunStep) (kf : LinuxK) : RealRun where
  init := s₀.mem
  start := fun n => if n = main then some s₀ else none
  states := fun n => if n = main then threadStates seq main else []
  output := (linuxOS vvar vdso fa).Output kf

/-- A live receipt of a real path from an X state: its raw actions, records, labels and
sources are exactly the path's, and its sources are the OBSERVED ones (r3, D2667). -/
def PathReceipt (M : RealSys) (X : LinuxK → State → Prop) (b : Receipt) : Prop :=
  X b.kernel b.start ∧ b.ending = none ∧ (∀ i m, ¬ b.history.birth i m) ∧
    ∃ ls kf sf, RealPath M b.kernel b.start b.history.seq b.history.ks ls kf sf ∧
      (∀ i, b.labels i = ((ls[i]?).map Prod.fst).join) ∧
      (∀ i l, ls[i]? = some l → b.history.source i = l.2) ∧
      b.run = runOf vvar vdso fa main b.start b.history.seq kf

/-- **(6)** `Executes` stays a field. This whole-run adapter, outside local adequacy (V 9868 (4)),
identifies it with the runs of real paths from X states. It replaces `Covers` and the receipt
source. -/
def ExecutesPaths (M : RealSys) (X : LinuxK → State → Prop) : Prop :=
  ∀ x, D.Executes x ↔ ∃ k₀ s₀ seq ks ls kf sf, X k₀ s₀ ∧ RealPath M k₀ s₀ seq ks ls kf sf ∧
    x = runOf vvar vdso fa main s₀ seq kf

/-- The fixed atomic law of a receipt: the step's own contract at its records. -/
def stepOK (b : Receipt) (i : Nat) (st : RunStep) : Prop :=
  ∃ k k', b.history.ks[i]? = some k ∧ b.history.ks[i + 1]? = some k' ∧
    AtomicAction vvar vdso fa real D tidOf main k k' st

/-- **(4a)** From paths to receipts (r3). Under adequacy and `ExecutesPaths`, there is a receipt
source with the fixed atomic law `stepOK` such that EVERY real path from an X state is an actual
receipt with exactly its raw actions, records, labels and observed sources. Every actual receipt
is a live path receipt. The source satisfies `StructInputs`, so
`structLink`/`sealLink` and their consumers are reused unchanged. -/
def ToReceipts (M : RealSys) (X : LinuxK → State → Prop) (filters : List (List Nat))
    (termFP : LinuxK → Nat → Nat → Prop) : Prop :=
  Adequate vvar vdso fa real D tidOf main M → ExecutesPaths vvar vdso fa D main M X →
    SealCut tidOf main filters X → Policy fa filters →
    ∃ S : Obs, S.termFP = termFP ∧ S.atomicOK = stepOK vvar vdso fa real D tidOf main ∧
      (∀ k₀ s₀ seq ks ls kf sf, X k₀ s₀ → RealPath M k₀ s₀ seq ks ls kf sf →
        ∃ b, S.actual b ∧ b.kernel = k₀ ∧ b.start = s₀ ∧ b.history.seq = seq ∧
          b.history.ks = ks ∧ (∀ i, b.labels i = ((ls[i]?).map Prod.fst).join) ∧
          ∀ i l, ls[i]? = some l → b.history.source i = l.2) ∧
      (∀ b, S.actual b → PathReceipt vvar vdso fa main M X b) ∧
      StructInputs vvar vdso fa real D tidOf main filters S X

/-! **(4b)** dropped (V 9868 (1)): a receipt's `CutExec`/`SCRun` fixes only registers and
memory continuity between steps, not whole-state equality, so an actual receipt is not a
`Path` (which chains `st.pre = s` on full states). A converse would need explicit continuity
in `CutExec` or a separate register/memory path. It is not claimed. -/

end OSWitness.Standard.SealStep
end
