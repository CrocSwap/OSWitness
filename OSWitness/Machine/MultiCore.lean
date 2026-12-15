/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Machine.Boundary
/-!
# Interleaved runs, happens-before and data races (DESIGN §13 A-F7b, D1555). Definitions only.

The machine-level terms of the DRF-SC premise (`OSWitness.Deploy.DrfScAArch64`).

* A `RunStep` is one step of one hardware thread: a Sail cycle, or an atomic step (a kernel event or
  an environment effect) with a declared PA footprint: the bytes it reads, writes and synchronizes
  on (futex words), and the thread it creates, if any.
* The accesses of a cycle come from the Sail event log (`State.events`: PA, size, access kind),
  never chosen. Synchronizing accesses are the conservative set (A-F7b item 6): explicit
  acquire/release (`AS_rel_or_acq`), i.e. LDAR*, STLR*, LDAXR*/STLXR*/LDAXP/STLXP and LSE atomics
  with A/L. Kernel and environment accesses are never synchronizing, except on their declared sync
  words, so they count toward races.
* Happens-before: program order, release→acquire on a PA, and thread creation. A race is a
  conflicting pair of accesses by different threads, not both synchronizing, with no
  happens-before between them.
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

structure RunStep where
  n : Nat
  kind : StepKind
  pre : State
  post : State

/-- The events a step logged (the log only grows). -/
def RunStep.events (st : RunStep) : List Event := st.post.events.toList.drop st.pre.events.size

def readsPA (e : Event) (p : Nat) : Prop :=
  match e with
  | .memRead pa size _ _ _ => pa ≤ p ∧ p < pa + size
  | _ => False

def writesPA (e : Event) (p : Nat) : Prop :=
  match e with
  | .memWrite pa size _ _ _ _ => pa ≤ p ∧ p < pa + size
  | _ => False

/-- An explicit acquire/release access. -/
def isSyncAccess (e : Event) : Prop :=
  match e with
  | .memRead _ _ _ (.AK_explicit k) _ => k.strength = .AS_rel_or_acq
  | .memWrite _ _ _ (.AK_explicit k) _ _ => k.strength = .AS_rel_or_acq
  | _ => False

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
  | .cycle => ∀ e ∈ st.events, (readsPA e p ∨ writesPA e p) → isSyncAccess e
  | .atomic _ _ s _ => s p

def RunStep.releases (st : RunStep) (p : Nat) : Prop :=
  match st.kind with
  | .cycle => ∃ e ∈ st.events, writesPA e p ∧ isSyncAccess e
  | .atomic _ _ s _ => s p

def RunStep.acquires (st : RunStep) (p : Nat) : Prop :=
  match st.kind with
  | .cycle => ∃ e ∈ st.events, readsPA e p ∧ isSyncAccess e
  | .atomic _ _ s _ => s p

def RunStep.spawns (st : RunStep) (m : Nat) : Prop :=
  match st.kind with
  | .atomic _ _ _ (some m') => m' = m
  | _ => False

/-- Happens-before between positions of `seq`. -/
inductive HB (seq : List RunStep) : Nat → Nat → Prop
  | po {i j : Nat} {a b : RunStep} : i < j → seq[i]? = some a → seq[j]? = some b → a.n = b.n →
      HB seq i j
  | sw {i j p : Nat} {a b : RunStep} : i < j → seq[i]? = some a → seq[j]? = some b →
      a.releases p → b.acquires p → HB seq i j
  | spawn {i j : Nat} {a b : RunStep} : i < j → seq[i]? = some a → seq[j]? = some b →
      a.spawns b.n → HB seq i j
  | trans {i j l : Nat} : HB seq i j → HB seq j l → HB seq i l

def Race (seq : List RunStep) : Prop :=
  ∃ (i j : Nat) (a b : RunStep) (p : Nat), i < j ∧ seq[i]? = some a ∧ seq[j]? = some b ∧ a.n ≠ b.n ∧
    (a.writes p ∧ (b.reads p ∨ b.writes p) ∨ b.writes p ∧ a.reads p) ∧
    ¬ (a.syncAt p ∧ b.syncAt p) ∧ ¬ HB seq i j

def SCRun (real : Type) [SailReal real] (atomicOK : Nat → RunStep → Prop) (init : PhysMem)
    (seq : List RunStep) : Prop :=
  (∀ (i : Nat) (st : RunStep), seq[i]? = some st →
    match st.kind with
    | .cycle => SailCycleV42 real st.pre st.post
    | .atomic _ w _ _ => atomicOK i st ∧ ∀ p, ¬ w p → st.post.mem[p]? = st.pre.mem[p]?) ∧
  (∀ st : RunStep, seq[0]? = some st → st.pre.mem = init) ∧
  (∀ (i : Nat) (a b : RunStep), seq[i]? = some a → seq[i + 1]? = some b →
    b.pre.mem = a.post.mem) ∧
  (∀ (i j : Nat) (a b : RunStep), seq[i]? = some a → seq[j]? = some b → i < j → a.n = b.n →
    (∀ (m : Nat) (c : RunStep), i < m → m < j → seq[m]? = some c → c.n ≠ a.n) → b.pre.regs = a.post.regs)

/-- Thread `n`'s first step starts at `start n` (when given). -/
def StartsAt (start : Nat → Option State) (seq : List RunStep) : Prop :=
  ∀ (i : Nat) (st : RunStep) (s : State), seq[i]? = some st → start st.n = some s →
    (∀ (m : Nat) (c : RunStep), m < i → seq[m]? = some c → c.n ≠ st.n) → st.pre.regs = s.regs

/-- Thread `n`'s states after each of its steps in `seq`. -/
def threadStates (seq : List RunStep) (n : Nat) : List State :=
  (seq.filter (fun st => st.n == n)).map (·.post)

/-- What a real run of the deployment shows. -/
structure RealRun where
  init : PhysMem
  start : Nat → Option State
  /-- Each hardware thread's state after each of its steps (EL0 cycles and kernel events). -/
  states : Nat → List State
  /-- The bytes that reached stdout and stderr. -/
  output : List (BitVec 8) × List (BitVec 8)

end OSWitness.Machine
end
