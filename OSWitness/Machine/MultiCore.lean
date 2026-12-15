/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Machine.Boundary
/-!
# Interleaved runs and data races (DESIGN §13 A-F7, D1548; burn-3 P1-P4). Definitions only.

The terms of the DRF-SC premise (`OSWitness.Chip.DrfScAArch64`).

* `SCRun real init seq`: `seq` is a sequentially consistent run. Every step is one Sail cycle
  (`SailCycleV42 real`) of one hardware thread on the single current memory. The first step starts
  from memory `init`, each step starts from the memory the previous one left, and a thread's next
  step starts from the registers its previous step produced.
* Accesses and races come from the Sail event log (`State.events`), at physical-address
  granularity. A *race* is two steps of different threads where one writes a PA byte the other
  reads or writes, and the two accesses are not both synchronizing. Synchronizing means explicit
  acquire/release (`AS_rel_or_acq`: LDAR*, STLR*, LDAXR*, STLXR*, LSE atomics with A/L). This is a
  conservative choice, open with Doug: LDAPR (RCpc), plain exclusives and DMB-fenced plain
  accesses are not synchronizing.
* Runs here are EL0 cycles only. Kernel events and environment effects as atomic steps are
  TODO(P4), open with Doug.
-/
@[expose] public noncomputable section
namespace OSWitness.Machine
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Physical memory, as `State.mem`. -/
abbrev PhysMem := Std.ExtHashMap Nat (BitVec 8)

/-- One step of an interleaved run: hardware thread `n` moves from `pre` to `post`. -/
structure RunStep where
  n : Nat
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

/-- `j` is the next position after `i` of the same thread. -/
def NextOwn (seq : List RunStep) (i j : Nat) : Prop :=
  ∃ (hi : i < seq.length) (hj : j < seq.length), i < j ∧ seq[j].n = seq[i].n ∧
    ∀ m (hm : m < seq.length), i < m → m < j → seq[m].n ≠ seq[i].n

def SCRun (real : Type) [SailReal real] (init : PhysMem) (seq : List RunStep) : Prop :=
  (∀ i (h : i < seq.length), SailCycleV42 real seq[i].pre seq[i].post) ∧
  (∀ (h : 0 < seq.length), seq[0].pre.mem = init) ∧
  (∀ i (h : i + 1 < seq.length), seq[i + 1].pre.mem = seq[i].post.mem) ∧
  (∀ i j, NextOwn seq i j →
    ∀ (hi : i < seq.length) (hj : j < seq.length), seq[j].pre.regs = seq[i].post.regs)

/-- Thread `n` starts at `start n` (when it is given). -/
def StartsAt (start : Nat → Option State) (seq : List RunStep) : Prop :=
  ∀ i (h : i < seq.length) s, start seq[i].n = some s →
    (∀ m (hm : m < seq.length), m < i → seq[m].n ≠ seq[i].n) → seq[i].pre.regs = s.regs

/-- Two steps of different threads make conflicting accesses that are not both synchronizing. -/
def Race (seq : List RunStep) : Prop :=
  ∃ i j, ∃ (hi : i < seq.length) (hj : j < seq.length), seq[i].n ≠ seq[j].n ∧
    ∃ e ∈ seq[i].events, ∃ e' ∈ seq[j].events, ∃ p,
      writesPA e p ∧ (readsPA e' p ∨ writesPA e' p) ∧ ¬ (isSyncAccess e ∧ isSyncAccess e')

/-- Thread `n`'s register sequence (after each of its steps) in `seq`. -/
def threadRegs (seq : List RunStep) (n : Nat) :=
  (seq.filter (fun st => st.n == n)).map (fun st => st.post.regs)

/-- The executions the chip allows from `init` and `start`: each hardware thread's state after
each of its steps, in program order. This is the chip's (architecturally allowed) behaviour. -/
structure MultiCore where
  allowed : PhysMem → (Nat → Option State) → (Nat → List State) → Prop

end OSWitness.Machine
end
