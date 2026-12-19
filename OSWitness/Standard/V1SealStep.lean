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
   shape: from every `X k₀ s₀`, along every path, the conclusion at every entry state.
3. `RealSys` and `Adequate`: the real machine's observed steps from a state, and the per-step
   premises. A hardware step is a Sail step (pointwise HwISAC). Its reads return the latest
   write in the current memory (`ReadsLatest`, single-thread stepwise memory). A kernel step
   meets its contract. `PlannedMemEquiv` states the planned route from SealC2At, walk-write
   coverage and range to `ReadsLatest` (IW `exec_val_ttw`).
4. `ToReceipts` and `FromReceipts`: the equivalence with today's receipt form, so
   `structLink`/`sealLink` are reused unchanged.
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

/-- Each read of a hardware cycle returns the latest write in the current memory: every
observed byte value is the Sail value from the cycle's start memory (`c.start.mem =
c.trace.mem`, single thread). -/
def ReadsLatest (c : CycleObs) : Prop :=
  ∀ i, c.trace.obs i = (Thread.bytesOfLog Thread.armCls c.trace.log c.trace.mem 0 0)[i].val

/-- HwISAC at one cycle (the pointwise form of `SealHwISAC`). -/
def PointwiseHwISAC (c : CycleObs) : Prop :=
  ∃ m' : Mem, HwISA (IsaWitness.Std.Cycle.machineTop real) c.trace (resetSeeV42 c.pre) m' ∧
    withMem c.post.mem
      (IsaWitness.Std.Cycle.machineTop real {resetSeeV42 c.pre with mem := m'}) = .ok () c.post

/-- **(3)** Per-step adequacy. A hardware step is a user cycle whose Sail step is the
observed one (pointwise HwISAC). Its reads return the latest write. A kernel, wake,
environment or repark step meets its contract. -/
structure Adequate (M : RealSys) : Prop where
  hw : ∀ k st c k', M.step k st (some c) k' →
    UserCycle real main st c ∧ PointwiseHwISAC real c ∧ k' = k
  mem : ∀ k st c k', M.step k st (some c) k' → ReadsLatest c
  kernel : ∀ k st k', M.step k st none k' → AtomicAction vvar vdso fa real D tidOf main k k' st

/-- Adequacy makes every real path a model path. -/
def RealIsModel (M : RealSys) : Prop :=
  Adequate vvar vdso fa real D tidOf main M → ∀ k s seq ks os kf sf,
    RealPath M k s seq ks os kf sf → Path vvar vdso fa real D tidOf main k s seq ks os kf sf

/-- The planned memory equivalence: on the real cycles, C2 conformance, walk-write coverage and
range give `ReadsLatest` (O-B3b, then IW `exec_val_ttw` per log). The converse is not
claimed. -/
def PlannedMemEquiv (M : RealSys) (C : ChipMemConfig)
    (covTTW : List Sail.ConcurrencyInterfaceV1.Event → Prop) : Prop :=
  let cyc := fun tr => ∃ k st c k', M.step k st (some c) k' ∧ tr = toIface c.trace
  Conformance.ConformsTraceV2 C cyc →
    (∀ k st c k', M.step k st (some c) k' → covTTW c.trace.log ∧ ∀ e ∈ c.trace.log, Thread.InRange e) →
    ∀ k st c k', M.step k st (some c) k' → ReadsLatest c

/-! ## 4. Equivalence with the receipt form -/

/-- The run of a path from `s₀` (main thread only), with the output of its last record. -/
def runOf (s₀ : State) (seq : List RunStep) (kf : LinuxK) : RealRun where
  init := s₀.mem
  start := fun n => if n = main then some s₀ else none
  states := fun n => if n = main then threadStates seq main else []
  output := (linuxOS vvar vdso fa).Output kf

/-- The source of each raw action, read from its kind and its label (a repark is marked
separately in `Obs.repark`). -/
def sourceOf (st : RunStep) (o : Option CycleObs) (k : LinuxK) (k' : LinuxK) : Source → Prop
  | .user => o.isSome
  | .entry t => o = none ∧ EntryStep real st.pre t ∧ KernelStep (linuxOS vvar vdso fa) real tidOf k k' st
  | .wake a b => o = none ∧ k.saved (tidOf st.n) = some a ∧ WakeRegs a b
  | .environment => o = none ∧ st.env = true
  | .repark => o = none ∧ ReparkStep (linuxOS vvar vdso fa) tidOf k k' st

/-- A live receipt of a real path from an X state. -/
def PathReceipt (M : RealSys) (X : LinuxK → State → Prop) (b : Receipt) : Prop :=
  X b.kernel b.start ∧ b.ending = none ∧ (∀ i m, ¬ b.history.birth i m) ∧
    ∃ os kf sf, RealPath M b.kernel b.start b.history.seq b.history.ks os kf sf ∧
      (∀ i, b.labels i = (os[i]?).join) ∧
      b.run = runOf vvar vdso fa main b.start b.history.seq kf ∧
      ∀ i st o k k', b.history.seq[i]? = some st → os[i]? = some o → b.history.ks[i]? = some k →
        b.history.ks[i + 1]? = some k' → sourceOf vvar vdso fa real tidOf st o k k' (b.history.source i)

/-- **(6)** `Executes` stays a field. This one premise identifies it with the runs of real
paths from X states, and it replaces `Covers` and the receipt source. -/
def ExecutesPaths (M : RealSys) (X : LinuxK → State → Prop) : Prop :=
  ∀ x, D.Executes x ↔ ∃ k₀ s₀ seq ks os kf sf, X k₀ s₀ ∧ RealPath M k₀ s₀ seq ks os kf sf ∧
    x = runOf vvar vdso fa main s₀ seq kf

/-- **(4a)** From paths to receipts: under adequacy and `ExecutesPaths`, the real paths give a
receipt source, with repark marks read from the steps, that satisfies `StructInputs`. Every
actual receipt is a live path receipt. So `structLink` gives `LinkFacts` with no receipt
rows. -/
def ToReceipts (M : RealSys) (X : LinuxK → State → Prop) (filters : List (List Nat))
    (termFP : LinuxK → Nat → Nat → Prop) : Prop :=
  Adequate vvar vdso fa real D tidOf main M → ExecutesPaths vvar vdso fa D main M X →
    SealCut tidOf main filters X → Policy fa filters →
    ∃ S : Obs, S.termFP = termFP ∧ (∀ b, S.actual b → PathReceipt vvar vdso fa real tidOf main M X b) ∧
      StructInputs vvar vdso fa real D tidOf main filters S X

/-- **(4b)** From receipts to paths: every actual receipt under `StructInputs` is a model path
from its cut, with the receipt's records and labels. -/
def FromReceipts (S : Obs) (X : LinuxK → State → Prop) (filters : List (List Nat)) : Prop :=
  StructInputs vvar vdso fa real D tidOf main filters S X → ∀ b, S.actual b →
    ∃ kf sf, Path vvar vdso fa real D tidOf main b.kernel b.start b.history.seq b.history.ks
      ((List.range b.history.seq.length).map b.labels) kf sf

end OSWitness.Standard.SealStep
end
