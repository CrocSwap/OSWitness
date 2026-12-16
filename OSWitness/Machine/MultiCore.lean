/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- A data access (burn-3 V1): explicit GPR accesses and the vector/zeroing data accesses (ASIMD,
SVE, SME, `DC ZVA`, GCS). Translation-table walks and their AF/DBM descriptor updates (`AK_ttw`),
instruction fetches (`AK_ifetch`) and cache/AT/SPE operations are not data accesses: they fall
under the C0 translation/TLB discipline. -/
def DataKind (kind : Sail.ConcurrencyInterfaceV1.Access_kind arm_acc_type) : Prop :=
  match kind with
  | .AK_explicit _ => True
  | .AK_arch (.SAcc_ASIMD _) => True
  | .AK_arch (.SAcc_SVE _) => True
  | .AK_arch (.SAcc_SME _) => True
  | .AK_arch (.SAcc_DCZero _) => True
  | .AK_arch (.SAcc_GCS _) => True
  | _ => False

def readsPA (e : Event) (p : Nat) : Prop :=
  match e with
  | .memRead pa size _ kind _ => DataKind kind ∧ pa ≤ p ∧ p < pa + size
  | _ => False

def writesPA (e : Event) (p : Nat) : Prop :=
  match e with
  | .memWrite pa size _ kind _ _ => DataKind kind ∧ pa ≤ p ∧ p < pa + size
  | _ => False

/-- A synchronizing access (A-F7e, D1573): an LDAR/STLR-family access, i.e. explicit, plain
(non-exclusive, non-RMW) and release/acquire (not RCpc). -/
def isSyncAccess (e : Event) : Prop :=
  match e with
  | .memRead _ _ _ (.AK_explicit k) _ => k.variety = .AV_plain ∧ k.strength = .AS_rel_or_acq
  | .memWrite _ _ _ (.AK_explicit k) _ _ => k.variety = .AV_plain ∧ k.strength = .AS_rel_or_acq
  | _ => False

/-- The 32-bit instruction word at the PC of `s`, read through the EL0 view (little-endian). -/
def instrWord (s : State) : Option (BitVec 32) := do
  let pc := s.regs._PC
  let b0 ← userMem s pc
  let b1 ← userMem s (pc + 1)
  let b2 ← userMem s (pc + 2)
  let b3 ← userMem s (pc + 3)
  pure (BitVec.ofNat 32 (b0.toNat + 0x100 * b1.toNat + 0x10000 * b2.toNat + 0x1000000 * b3.toNat))

/-- DRAFT 5c (probe, D1573 follow-up): the LDAR/STLR instruction class (LDAR/LDARB/LDARH and
STLR/STLRB/STLRH; `o0 = 1`). LDLAR/STLLR (FEAT_LOR, `o0 = 0`) log the same access kind (`AV_plain`,
`AS_rel_or_acq`: the Sail `AccessDescriptor_to_Access_kind` drops `limitedordered`) but are ordered
only within a LORegion, so they are excluded by instruction class. Fixed bits: size:001000:1:L:0:
11111:o0=1:11111. -/
def ldarStlrClass (w : BitVec 32) : Prop := w &&& 0x3FBFFC00#32 = 0x089FFC00#32

/-- A synchronizing access of a cycle from state `s`: an LDAR/STLR-family access (`isSyncAccess`)
made by an instruction of the LDAR/STLR class (DRAFT 5c). -/
def SyncAccessAt (s : State) (e : Event) : Prop :=
  isSyncAccess e ∧ ∃ w, instrWord s = some w ∧ ldarStlrClass w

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
  /-- The bytes the execution wrote to stdout and stderr, in order. -/
  output : List (BitVec 8) × List (BitVec 8)

end OSWitness.Machine
end
