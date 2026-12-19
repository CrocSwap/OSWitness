/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SealLink

/-! D2660 · design note, statements only (no proofs, not for main). The goal is to remove the
execution object from the hypotheses. The seal path becomes a transition system over
`(LinuxK, State)`. The card quantifies over its finite paths from every X state, and per-step
adequacy premises about the real machine replace the receipt rows. Every theorem here is a
`Prop` (a `def`), stated and not proved.

1. `SealStep`: one step of the main thread. Either a user cycle (its Sail step, its hardware
   cycle label with the memory events, EL0 to EL0, record kept), or one atomic action under the
   F1-F5 laws: `KernelStep`, `WakeStep`, `EnvAtomicStep` or `ReparkStep`, with no spawn.
2. `Path`: finite paths of `SealStep` with their records and labels. `CardForm` is the card's
   shape: from every `X k₀ s₀`, along every path, the conclusion at every entry state. That is
   safety at prefix endpoints only: no continuation, window or output claim.
3. `RealSys` and `Adequate`: the real machine's observed steps from a state, and the per-step
   premises, each a separate field: shape and replay label, pointwise HwISAC, the Sail step
   (more than HwISAC), reads return the latest write (`ReadsLatest`, reads only), and a kernel
   step meets its contract. `PlannedMemEquiv` states the planned route from SealC2At, walk-write
   coverage and range to `ReadsLatest` (IW `exec_val_ttw`).
4. `ToReceipts`: paths to today's receipt form, one direction, so `structLink`/`sealLink` are
   reused unchanged. The converse is dropped (r2, V 9868).
5. Rows: see `D2660-note.md`.
6. `ExecutesPaths`: `D.Executes` stays a field (21 uses). One premise identifies it with the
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
inductive PathOf (R : LinuxK → RunStep → Option CycleObs → LinuxK → Prop) :
    LinuxK → State → List RunStep → List LinuxK → List (Option CycleObs) → LinuxK → State → Prop
  | nil (k : LinuxK) (s : State) : PathOf R k s [] [k] [] k s
  | cons {k k' kf : LinuxK} {s sf : State} {st : RunStep} {o : Option CycleObs}
      {rest : List RunStep} {ks : List LinuxK} {os : List (Option CycleObs)} :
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

/-- The real machine: its observed steps of the main thread from a record and state. -/
structure RealSys where
  step : LinuxK → RunStep → Option CycleObs → LinuxK → Prop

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

/-- **(3)** Per-step adequacy, local to one observed step. Each field is a separate
premise. `sail` is MORE than pointwise HwISAC: it asserts the Sail step itself, and the replay
`Label` (V 9868 (3)). `mem` is read-only (`ReadsLatest`) and is not used to derive `sail`.
Coverage (that `M.step` is all the steps) is not here: it is the whole-run adapter
`ExecutesPaths`. -/
structure Adequate (M : RealSys) : Prop where
  shape : ∀ k st c k', M.step k st (some c) k' →
    st.n = main ∧ st.kind = .cycle ∧ st.env = false ∧ Label st (some c) ∧
      st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2 ∧ k' = k
  isa : ∀ k st c k', M.step k st (some c) k' → PointwiseHwISAC real c
  sail : ∀ k st c k', M.step k st (some c) k' → SailCycleV42 real st.pre st.post
  mem : ∀ k st c k', M.step k st (some c) k' → ReadsLatest c
  kernel : ∀ k st k', M.step k st none k' → AtomicAction vvar vdso fa real D tidOf main k k' st

/-- Adequacy makes every real path a model path. -/
def RealIsModel (M : RealSys) : Prop :=
  Adequate vvar vdso fa real D tidOf main M → ∀ k s seq ks os kf sf,
    RealPath M k s seq ks os kf sf → Path vvar vdso fa real D tidOf main k s seq ks os kf sf

/-- The planned memory equivalence: on the real cycles, C2 conformance, walk-write coverage and
range give `ReadsLatest` (O-B3b, then IW `exec_val_ttw` per log). The converse is not
claimed. -/
def PlannedMemEquiv (M : RealSys) (C : ChipMemConfig) : Prop :=
  let cyc := fun tr => ∃ k st c k', M.step k st (some c) k' ∧ tr = toIface c.trace
  Conformance.ConformsTraceV2 C cyc →
    (∀ k st c k', M.step k st (some c) k' →
      c.trace.singleThreaded ∧ Thread.CoveredTTW Thread.armCls c.trace.log ∧
        (∀ e ∈ c.trace.log, Thread.InRange e)) →
    ∀ k st c k', M.step k st (some c) k' → ReadsLatest c

/-! ## 4. Equivalence with the receipt form -/

/-- The run of a path from `s₀` (main thread only), with the output of its last record. -/
def runOf (s₀ : State) (seq : List RunStep) (kf : LinuxK) : RealRun where
  init := s₀.mem
  start := fun n => if n = main then some s₀ else none
  states := fun n => if n = main then threadStates seq main else []
  output := (linuxOS vvar vdso fa).Output kf

/-- The source recorded for a raw action is its actual one: a label exactly for a user cycle, and
the receipt's own local law at that source (`Local`). For `.entry t`, `t` is the actual entry
state of the kernel step; for `.wake a b`, the actual saved and restored registers (V 9868 (2)). -/
def sourceOf (st : RunStep) (o : Option CycleObs) (k k' : LinuxK) (src : Source) : Prop :=
  (o.isSome ↔ src = .user) ∧ Local vvar vdso fa real D tidOf k k' st src

/-- A live receipt of a real path from an X state. -/
def PathReceipt (M : RealSys) (X : LinuxK → State → Prop) (b : Receipt) : Prop :=
  X b.kernel b.start ∧ b.ending = none ∧ (∀ i m, ¬ b.history.birth i m) ∧
    ∃ os kf sf, RealPath M b.kernel b.start b.history.seq b.history.ks os kf sf ∧
      (∀ i, b.labels i = (os[i]?).join) ∧
      b.run = runOf vvar vdso fa main b.start b.history.seq kf ∧
      ∀ i st o k k', b.history.seq[i]? = some st → os[i]? = some o → b.history.ks[i]? = some k →
        b.history.ks[i + 1]? = some k' → sourceOf vvar vdso fa real D tidOf st o k k' (b.history.source i)

/-- **(6)** `Executes` stays a field. This whole-run adapter, outside local adequacy (V 9868 (4)),
identifies it with the runs of real paths from X states. It replaces `Covers` and the receipt
source. -/
def ExecutesPaths (M : RealSys) (X : LinuxK → State → Prop) : Prop :=
  ∀ x, D.Executes x ↔ ∃ k₀ s₀ seq ks os kf sf, X k₀ s₀ ∧ RealPath M k₀ s₀ seq ks os kf sf ∧
    x = runOf vvar vdso fa main s₀ seq kf

/-- The fixed atomic law of a receipt: the step's own contract at its records. -/
def stepOK (b : Receipt) (i : Nat) (st : RunStep) : Prop :=
  ∃ k k', b.history.ks[i]? = some k ∧ b.history.ks[i + 1]? = some k' ∧
    AtomicAction vvar vdso fa real D tidOf main k k' st

/-- **(4a)** From paths to receipts (r2). Under adequacy and `ExecutesPaths`, there is a receipt
source with the fixed atomic law `stepOK` such that EVERY real path from an X state is an actual
receipt with exactly its raw actions, records and labels. Every actual receipt is a live path
receipt whose sources are the actual ones. The source satisfies `StructInputs`, so
`structLink`/`sealLink` and their consumers are reused unchanged. -/
def ToReceipts (M : RealSys) (X : LinuxK → State → Prop) (filters : List (List Nat))
    (termFP : LinuxK → Nat → Nat → Prop) : Prop :=
  Adequate vvar vdso fa real D tidOf main M → ExecutesPaths vvar vdso fa D main M X →
    SealCut tidOf main filters X → Policy fa filters →
    ∃ S : Obs, S.termFP = termFP ∧ S.atomicOK = stepOK vvar vdso fa real D tidOf main ∧
      (∀ k₀ s₀ seq ks os kf sf, X k₀ s₀ → RealPath M k₀ s₀ seq ks os kf sf →
        ∃ b, S.actual b ∧ b.kernel = k₀ ∧ b.start = s₀ ∧ b.history.seq = seq ∧
          b.history.ks = ks ∧ ∀ i, b.labels i = (os[i]?).join) ∧
      (∀ b, S.actual b → PathReceipt vvar vdso fa real D tidOf main M X b) ∧
      StructInputs vvar vdso fa real D tidOf main filters S X

/-! **(4b)** dropped (V 9868 (1)): a receipt's `CutExec`/`SCRun` fixes only registers and
memory continuity between steps, not whole-state equality, so an actual receipt is not a
`Path` (which chains `st.pre = s` on full states). A converse would need explicit continuity
in `CutExec` or a separate register/memory path. It is not claimed. -/

end OSWitness.Standard.SealStep
end
