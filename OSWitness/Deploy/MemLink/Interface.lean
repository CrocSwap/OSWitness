/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
public import IsaWitness.Release.Export.MemModelC2
/-!
# The memory-model trust link: interface (D2168)

`Trust` (D1583) asks, per real run, for a sequential run `SeqRunK` whose `.cycle` steps are whole
Sail cycles (`SailCycleV42`). This interface splits that cycle clause off:
* `CycleProj` (NEW premise data): the deployment's recording of each EL0 cycle of a real run:
  the bridge hardware trace (Sail-format log, memory, observed read bytes) and the thread's
  architectural states at the cycle's start and end;
* `HwISAC`: HwISA (D1684) at each recorded cycle, with the cycle's result (`.ok`, end state);
* `TrustLink` (O-Linux over the projection): a sequential run whose `.cycle` steps ARE the
  recorded cycles, in order, each run against the sequential memory;
* C2 (`ConformsTraceV2`) over the recorded traces (`ExecutesC`).
`SailCycleOfMemModel`: C2 + `HwISAC` + `CovRange` give `SailCycleV42` at every recorded cycle.
`TrustOfLink`: with `TrustLink`, they give `Trust`.
-/
@[expose] public noncomputable section
namespace OSWitness.Deploy.MemLink
open Sail OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

/-- One recorded EL0 cycle: its bridge hardware trace (Sail-format event log, the memory it ran
against, the bytes the hardware returned for its explicit reads) and the thread's architectural
state at its start (`pre`) and end (`post`); `pre.mem`/`post.mem` are not read. -/
structure CycleObs where
  trace : HwTrace
  pre : State
  post : State

/-- **The cycle projection** (NEW deployment-observation premise, D2168): for a real run `x`,
`obs x j` is the `j`-th whole EL0 Sail cycle of the deployment's thread, in program order. -/
structure CycleProj where
  obs : RealRun → Nat → Option CycleObs

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- The executed cycle traces: C2's `Executes` (replaces the brief's `Executes'`). -/
def ExecutesC (P : CycleProj) (tr : Conformance.HwTrace) : Prop :=
  ∃ x j c, D.Executes x ∧ P.obs x j = some c ∧ tr = toIface c.trace

/-- **C2 at the recorded cycles**: `ConformsTraceV2` (D1629/D1631) over the projection's
traces. -/
def C2At (C : ChipMemConfig) (P : CycleProj) : Prop :=
  Conformance.ConformsTraceV2 C (ExecutesC O D P)

/-- **HwISA at the recorded cycles** (D1684, with the result): the hardware ran one Sail cycle from
the recorded start state (decoder latch cleared) with some memory `m'`, `HwISA` holds, and the
run ended `.ok` in the recorded end state (up to memory). -/
def HwISAC (P : CycleProj) : Prop :=
  ∀ x, D.Executes x → ∀ j c, P.obs x j = some c → ∃ m' : Mem,
    HwISA (ArmFull.Functions.__TopLevel (real := real) ()) c.trace (resetSeeV42 c.pre) m' ∧
    withMem c.post.mem
      (ArmFull.Functions.__TopLevel (real := real) () {resetSeeV42 c.pre with mem := m'}) =
      .ok () c.post

/-- The bridge's log scope (`Covered`, `InRange`) at the recorded cycles. -/
def CovRange (P : CycleProj) : Prop :=
  ∀ x, D.Executes x → ∀ j c, P.obs x j = some c →
    ∀ e ∈ c.trace.log, Thread.Covered Thread.armCls e ∧ Thread.InRange e

/-- `SCRun` with the `.cycle` clause as a parameter (`SCRun real = SCRunWith (SailCycleV42 …)`). -/
def SCRunWith (cyc : Nat → RunStep → Prop) (atomicOK : Nat → RunStep → Prop) (init : PhysMem)
    (seq : List RunStep) : Prop :=
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st →
    match st.kind with
    | .cycle => st.env = false ∧ cyc i st
    | .atomic _ w _ _ => atomicOK i st ∧ ∀ p, ¬ w p → st.post.mem[p]? = st.pre.mem[p]?) ∧
  (∀ st : RunStep, seq[0]? = some st → st.pre.mem = init) ∧
  (∀ (i : Nat) (a b : RunStep), seq[i]? = some a → seq[i + 1]? = some b →
    b.pre.mem = a.post.mem) ∧
  (∀ (i j : Nat) (a b : RunStep), seq[i]? = some a → seq[j]? = some b → i < j → a.n = b.n →
    (∀ (m : Nat) (c : RunStep), i < m → m < j → seq[m]? = some c → c.n ≠ a.n) →
    b.pre.regs = a.post.regs)

/-- `SeqRunK` with the `.cycle` clause as a parameter (it may read the whole `seq`). -/
def SeqRunKWith (cyc : List RunStep → Nat → RunStep → Prop) (main : Nat) (x : RealRun)
    (k0 : O.K) (seq : List RunStep) (ks : List O.K) : Prop :=
  ks.length = seq.length + 1 ∧ ks[0]? = some k0 ∧
  SCRunWith (cyc seq) (fun i st => ∃ k k', ks[i]? = some k ∧ ks[i + 1]? = some k' ∧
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

/-- `SeqAArch64` with the `.cycle` clause as a parameter. -/
def SeqAArch64With (cyc : List RunStep → Nat → RunStep → Prop) (main : Nat) (x : RealRun) :
    Prop :=
  SingleThread main x →
  ∃ k0 seq ks kf, LaunchK O tidOf main x k0 ∧ LaunchGround O D tidOf main x k0 ∧
    SeqRunKWith O real D tidOf cyc main x k0 seq ks ∧
    (threadStates seq main).map userSide = (x.states main).map userSide ∧
    ks.getLast? = some kf ∧ O.Output kf = x.output

/-- The position of step `i` among `seq`'s `.cycle` steps. -/
def cycleIdx (seq : List RunStep) (i : Nat) : Nat :=
  ((seq.take i).filter fun st => match st.kind with | .cycle => true | _ => false).length

/-- Step `i` (a `.cycle` step) is the recorded cycle at its position: it starts at the recorded
start state with the recorded trace's memory and ends at the recorded end state with that
memory's replay of the logged writes. -/
def Recorded (P : CycleProj) (x : RealRun) (seq : List RunStep) (i : Nat) (st : RunStep) :
    Prop :=
  ∃ c, P.obs x (cycleIdx seq i) = some c ∧ st.pre = {c.pre with mem := c.trace.mem} ∧
    st.post = {c.post with mem := replayWrites c.trace.log c.trace.mem}

/-- **O-Linux over the projection** (replaces evidence (1) of the `SeqAArch64` row; keeps (2)):
`Trust` with every `.cycle` step a recorded cycle instead of a Sail cycle. -/
def TrustLink (P : CycleProj) (main : Nat) : Prop :=
  ∀ x, D.Executes x → SeqAArch64With O real D tidOf (Recorded P x) main x

/-- **Statement 1** (`sailCycle_of_memmodel`): C2 over the recorded traces, `HwISAC` and the
log scope make every recorded cycle a Sail cycle against its trace's memory. -/
def SailCycleOfMemModel : Prop :=
  ∀ (C : ChipMemConfig) (P : CycleProj), C2At O D C P →
    HwISAC O real D P → CovRange O D P →
    ∀ x, D.Executes x → ∀ j c, P.obs x j = some c →
      SailCycleV42 real {c.pre with mem := c.trace.mem}
        {c.post with mem := replayWrites c.trace.log c.trace.mem}

/-- **Statement 2** (`trust_of_link`): `Trust` becomes C2 → HwISA → O-Linux (`TrustLink`). -/
def TrustOfLink (main : Nat) : Prop :=
  ∀ (C : ChipMemConfig) (P : CycleProj), C2At O D C P →
    HwISAC O real D P → CovRange O D P → TrustLink O real D tidOf P main →
    Trust O real D tidOf main

/-! ### From a run position (D2311, Doug D2334): the post-seal link

The same link, read from a recorded cycle of the run instead of from launch. The start position
is a function of the run (`sealPos`), never chosen by a view. The start kernel record is any
record the statement chooses with the run, meeting a condition `Start` that may read the run, the
record and the chosen suffix (e.g. the seal record that ends the pre-seal view, the split of the
run's states, and the body facts of the suffix). -/

/-- The PC a recorded cycle starts at. -/
def CycleObs.pc (c : CycleObs) : VA := c.pre.regs._PC

/-- The state a recorded cycle starts in, with its trace's memory. -/
def CycleObs.start (c : CycleObs) : State := {c.pre with mem := c.trace.mem}

/-- `n` is the first recorded cycle of `x` that starts at `r`. -/
def FirstAt (P : CycleProj) (r : VA) (x : RealRun) (n : Nat) : Prop :=
  (∃ c, P.obs x n = some c ∧ c.pc = r) ∧ ∀ m < n, ∀ c, P.obs x m = some c → c.pc ≠ r

/-- The first recorded cycle of `x` that starts at `r` (e.g. the seal routine's return), if any.
There is at most one first such cycle, so this is a function of the run. -/
def sealPos (P : CycleProj) (r : VA) (x : RealRun) : Option Nat :=
  open Classical in
  if h : ∃ n, FirstAt P r x n then some (Classical.choose h) else none

/-- `sealPos` is one position (`sealPos_unique`). -/
def SealPosUnique : Prop :=
  ∀ (P : CycleProj) (r : VA) (x : RealRun) (n m : Nat),
    sealPos P r x = some n → sealPos P r x = some m → n = m

/-- `sealPos` is the first recorded cycle at `r` (`sealPos_spec`). -/
def SealPosSpec : Prop :=
  ∀ (P : CycleProj) (r : VA) (x : RealRun) (n : Nat), sealPos P r x = some n → FirstAt P r x n

/-- Step `i` (a `.cycle` step) is the recorded cycle `n` places after its position. -/
def RecordedFrom (P : CycleProj) (x : RealRun) (n : Nat) (seq : List RunStep) (i : Nat)
    (st : RunStep) : Prop :=
  ∃ c, P.obs x (n + cycleIdx seq i) = some c ∧ st.pre = c.start ∧
    st.post = {c.post with mem := replayWrites c.trace.log c.trace.mem}

/-- `SeqRunKWith` from the state `s0` instead of from launch: memory and registers start at
`s0`, and the first step is a cycle. -/
def SeqRunKFromWith (cyc : List RunStep → Nat → RunStep → Prop) (main : Nat) (s0 : State)
    (k0 : O.K) (seq : List RunStep) (ks : List O.K) : Prop :=
  ks.length = seq.length + 1 ∧ ks[0]? = some k0 ∧
  SCRunWith (cyc seq) (fun i st => ∃ k k', ks[i]? = some k ∧ ks[i + 1]? = some k' ∧
    (KernelStep O real tidOf k k' st ∨ WakeStep O tidOf k k' st ∨
      EnvAtomicStep O D tidOf k k' st)) s0.mem seq ∧
  (∃ st, seq[0]? = some st ∧ st.kind = .cycle ∧ st.pre.regs = s0.regs) ∧
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.n = main) ∧
  (∀ (i : Nat) (st : RunStep) (r w y : Nat → Prop) (sp : Option Nat), seq[i]? = some st →
    st.kind = .atomic r w y sp → sp = none) ∧
  (∀ (i : Nat) (st : RunStep) (k : O.K), seq[i]? = some st → st.kind = .cycle →
    ks[i]? = some k → ks[i + 1]? = some k) ∧
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st → st.kind = .cycle →
    st.pre.regs.PSTATE.EL = 0#2 ∧ st.post.regs.PSTATE.EL = 0#2)

/-- `SeqAArch64With` from the state `s0`: a start record `kS` and a sequential run `seq`/`ks`
from it to the end of `x`, whose user-side states are the last ones of `x`, meeting
`Start x s0 kS seq ks`. The record and the run are chosen together (as `LaunchK`'s record), so
every ghost fact and index `Start` states is of that one suffix. -/
def SeqAArch64From (cyc : List RunStep → Nat → RunStep → Prop)
    (Start : RealRun → State → O.K → List RunStep → List O.K → Prop) (main : Nat) (x : RealRun)
    (s0 : State) : Prop :=
  SingleThread main x →
  ∃ kS seq ks kf, Start x s0 kS seq ks ∧ SeqRunKFromWith O real D tidOf cyc main s0 kS seq ks ∧
    (threadStates seq main).map userSide <:+ (x.states main).map userSide ∧
    ks.getLast? = some kf ∧ O.Output kf = x.output

/-- **O-Linux over the projection from a run position** (D2311 S1a): at `pos x` (when the run
reaches it), the rest of `x` is a sequential run of recorded cycles from the recorded start
state, from a start record meeting `Start`. Says nothing about a run with `pos x = none`. -/
def TrustLinkFrom (P : CycleProj) (main : Nat) (pos : RealRun → Option Nat)
    (Start : RealRun → State → O.K → List RunStep → List O.K → Prop) : Prop :=
  ∀ x, D.Executes x → ∀ n c, pos x = some n → P.obs x n = some c →
    SeqAArch64From O real D tidOf (RecordedFrom P x n) Start main x c.start

/-- `Trust` from a run position: as `TrustLinkFrom`, with every `.cycle` step a Sail cycle. -/
def TrustFrom (P : CycleProj) (main : Nat) (pos : RealRun → Option Nat)
    (Start : RealRun → State → O.K → List RunStep → List O.K → Prop) : Prop :=
  ∀ x, D.Executes x → ∀ n c, pos x = some n → P.obs x n = some c →
    SeqAArch64From O real D tidOf (fun _ _ st => SailCycleV42 real st.pre st.post) Start main x
      c.start

/-- **Statement 3** (`trust_of_linkFrom`): `TrustFrom` becomes C2 → HwISA → `TrustLinkFrom`. -/
def TrustOfLinkFrom (main : Nat) : Prop :=
  ∀ (C : ChipMemConfig) (P : CycleProj) (pos : RealRun → Option Nat)
    (Start : RealRun → State → O.K → List RunStep → List O.K → Prop),
    C2At O D C P → HwISAC O real D P → CovRange O D P →
    TrustLinkFrom O real D tidOf P main pos Start → TrustFrom O real D tidOf P main pos Start
end OSWitness.Deploy.MemLink
end
