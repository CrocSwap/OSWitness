/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Export.UserMachine
public import OSWitness.Machine.Boundary
/-!
# Interleaved runs and data races (DESIGN §13 A-F7b, D1555). Definitions only.

The machine-level terms of the trusted premise (`OSWitness.Deploy.SeqAArch64`, single-threaded) and of the v2 DRF-SC draft (`OSWitness.Drafts.DrfScAArch64`, which also holds `Race`).

* A `RunStep` is one step of one hardware thread: a Sail cycle, or an atomic step (a kernel event or
  an environment effect) with a declared PA footprint: the bytes it reads, writes and synchronizes
  on (futex words), and the thread it creates, if any.
* The accesses of a cycle come from the Sail event log (`State.events`: PA, size, access kind),
  never chosen. Only data accesses count (`DataKind`). Synchronizing accesses are the LDAR/STLR family only (A-F7e, Doug D1573):
  plain (non-exclusive, non-RMW) explicit load-acquire/store-release (`AV_plain`, `AS_rel_or_acq`),
  all sizes. LDAPR* (RCpc), LDAXR/STLXR/LDAXP/STLXP and LSE CAS/SWP/LD<op> are NOT synchronizing
  even with A/L; they are added back only with the §14 proof (Watt et al. PLDI 2020 covers exactly
  LDAR/STLR). Kernel and environment accesses are never synchronizing, except on their declared sync
  words, so they count toward races.
* A race is two conflicting accesses (different threads, same PA byte, at least one write, not
  both synchronizing) that are ADJACENT in an SC run (the standard definition; boss directive on
  D1555). Kernel events and environment effects are atomic steps between accesses. A created
  thread's first step comes after the step that creates it.
* `SCRun real atomicOK init seq`: an SC run from memory `init` on one memory. Cycles are
  `SailCycleV42 real` steps; atomic steps satisfy `atomicOK` and change memory only inside their
  declared writes.
* `RealRun`: what a real run of the deployment shows: initial memory and thread states, each
  thread's states after each of its steps, and the output.
-/
@[expose] public noncomputable section
namespace OSWitness.Machine
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Physical memory, as `State.mem`. -/
abbrev PhysMem := Std.ExtHashMap Nat (BitVec 8)

inductive StepKind where
  | cycle
  /-- A kernel event or environment effect: PA bytes read, written, synchronized on; a created
  thread. -/
  | atomic (reads writes sync : Nat → Prop) (spawns : Option Nat)

/-- A step of the run. `n` is the hardware thread whose state `pre`/`post` are. `env` marks a step of
the kernel ENVIRONMENT AGENT (A-F7d): a background kernel effect on thread `n`'s view, not a step
of the program thread `n`. -/
structure RunStep where
  n : Nat
  env : Bool
  kind : StepKind
  pre : State
  post : State

/-- The events a step logged (the log only grows). -/
def RunStep.events (st : RunStep) : List Event := st.post.events.toList.drop st.pre.events.size

abbrev DataKind := IsaWitness.Std.AccessEvent.DataKind
abbrev readsPA := IsaWitness.Std.AccessEvent.readsPA
abbrev writesPA := IsaWitness.Std.AccessEvent.writesPA
abbrev isSyncAccess := IsaWitness.Std.AccessEvent.isSyncAccess
abbrev instrWord := IsaWitness.Std.AccessEvent.instrWord
abbrev ldarStlrClass := IsaWitness.Std.AccessEvent.ldarStlrClass
abbrev SyncAccessAt := IsaWitness.Std.AccessEvent.SyncAccessAt

def RunStep.reads (st : RunStep) (p : Nat) : Prop :=
  match st.kind with
  | .cycle => ∃ e ∈ st.events, readsPA e p
  | .atomic r _ _ _ => r p

def RunStep.writes (st : RunStep) (p : Nat) : Prop :=
  match st.kind with
  | .cycle => ∃ e ∈ st.events, writesPA e p
  | .atomic _ w _ _ => w p

/-- Every access of the step to `p` synchronizes. -/
def RunStep.syncAt (st : RunStep) (p : Nat) : Prop :=
  match st.kind with
  | .cycle => ∀ e ∈ st.events, (readsPA e p ∨ writesPA e p) → SyncAccessAt st.pre e
  | .atomic _ _ s _ => s p

def RunStep.spawns (st : RunStep) (m : Nat) : Prop :=
  match st.kind with
  | .atomic _ _ _ (some m') => m' = m
  | _ => False

/-- The agent of a step: program thread `n`, or the environment agent (`none`). -/
def RunStep.agent (st : RunStep) : Option Nat := if st.env then none else some st.n

/-- A sequentially consistent run. A `.cycle` step is a whole Sail cycle of program thread `n`, never
an environment step (G1, D1678: the environment agent runs no ISA cycles). -/
def SCRun (real : Type) [SailReal real] (atomicOK : Nat → RunStep → Prop) (init : PhysMem)
    (seq : List RunStep) : Prop :=
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st →
    match st.kind with
    | .cycle => st.env = false ∧ SailCycleV42 real st.pre st.post
    | .atomic _ w _ _ => atomicOK i st ∧ ∀ p, ¬ w p → st.post.mem[p]? = st.pre.mem[p]?) ∧
  (∀ st : RunStep, seq[0]? = some st → st.pre.mem = init) ∧
  (∀ (i : Nat) (a b : RunStep), seq[i]? = some a → seq[i + 1]? = some b →
    b.pre.mem = a.post.mem) ∧
  (∀ (i j : Nat) (a b : RunStep), seq[i]? = some a → seq[j]? = some b → i < j → a.n = b.n →
    (∀ (m : Nat) (c : RunStep), i < m → m < j → seq[m]? = some c → c.n ≠ a.n) → b.pre.regs = a.post.regs)

/-- Thread `n`'s first step starts at `start n` when given. A thread with no start is created
during the run: some earlier step spawns it. -/
def StartsAt (start : Nat → Option State) (seq : List RunStep) : Prop :=
  (∀ (i : Nat) (st : RunStep) (s : State), seq[i]? = some st → start st.n = some s →
    (∀ (m : Nat) (c : RunStep), m < i → seq[m]? = some c → c.n ≠ st.n) → st.pre.regs = s.regs) ∧
  (∀ (j : Nat) (b : RunStep), seq[j]? = some b → start b.n = none →
    ∃ (i : Nat) (a : RunStep), i < j ∧ seq[i]? = some a ∧ a.spawns b.n)

/-- Thread `n`'s states after each of its own (non-environment) steps in `seq`. -/
def threadStates (seq : List RunStep) (n : Nat) : List State :=
  (seq.filter (fun st => st.n == n && !st.env)).map (·.post)

/-- One real execution of the deployment on the hardware (D1580). It is an abstract record of an
EXECUTION, not a recording: the theorems are claims about executions, and the trusted premise
(`Deploy.SeqAArch64`) is the only link between this record and the hardware. -/
structure RealRun where
  /-- Physical memory when the program's first instruction is about to run (after the kernel loaded
  it). -/
  init : PhysMem
  /-- Each hardware thread's machine state at its first EL0 instruction, if it runs from launch
  (in v1, only the one thread `main`). -/
  start : Nat → Option State
  /-- Each hardware thread's state at each of its instruction boundaries in the execution: after
  each EL0 instruction and after each kernel event that returns to it. Only the user-visible part
  (`userSide`: registers, EL0 mappings, EL0 memory) is compared with a model run (probe 5a); the
  Sail event log, cycle counts, choice state and memory outside the EL0 view are not. -/
  states : Nat → List State
  /-- The bytes that this program itself wrote to stdout and stderr, in order. What anybody else writes to the same file or
  terminal is not in it: another process, also a child, the terminal itself (an echo), or Linux on its own account (the
  record of process accounting at the end of a program, kernel/acct.c:518-538). -/
  output : List (BitVec 8) × List (BitVec 8)

end OSWitness.Machine
end
