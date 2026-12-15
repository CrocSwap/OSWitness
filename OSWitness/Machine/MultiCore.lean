/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Machine.Boundary
/-!
# Multi-core executions and sequentially consistent runs (DESIGN §13 A-F7, D1548). Definitions only.

`MultiCore` is an abstract execution of several hardware threads on the chip. The Chip layer fixes
it, and the Standard layer relates its thread numbers to the contract's `Tid`. `SCRun real states seq`
says `seq` interleaves the threads' states into one run of Sail cycles over a single memory, with
each thread's registers as in `states`. These are the terms of the DRF-SC premise
(`OSWitness.Chip.DrfScAArch64`).
-/
@[expose] public noncomputable section
namespace OSWitness.Machine
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
open IsaWitness.Std (State)
set_option autoImplicit false

structure MultiCore where
  Exec : Type
  /-- The EL0 states hardware thread `n` passes through in `x`, in its program order. -/
  states : Exec → Nat → List State
  /-- Two different threads make conflicting accesses (at least one a write) to `va` in `x`. -/
  conflict : Exec → VA → Prop
  /-- Every access to `va` in `x` is an acquire, release or exclusive access. -/
  syncOnly : Exec → VA → Prop

/-- `j` is the next position after `i` of the same thread. -/
def NextOwn (seq : List (Nat × State)) (i j : Nat) : Prop :=
  ∃ (hi : i < seq.length) (hj : j < seq.length), i < j ∧ seq[j].1 = seq[i].1 ∧
    ∀ m (hm : m < seq.length), i < m → m < j → seq[m].1 ≠ seq[i].1

/-- `seq` is a sequentially consistent run: each position steps its thread by one Sail cycle on the
current memory; the next position sees the memory that step left, and the thread's next position
has the registers it produced. Each thread's register sequence is the one in `states`. -/
def SCRun (real : Type) [SailReal real] (states : Nat → List State) (seq : List (Nat × State)) :
    Prop :=
  (∀ n, (seq.filter (fun p => p.1 == n)).map (fun p => p.2.regs) = (states n).map (·.regs)) ∧
  ∀ i (hi : i + 1 < seq.length), ∃ t, SailCycleV42 real seq[i].2 t ∧ seq[i + 1].2.mem = t.mem ∧
    ∀ j (hj : j < seq.length), NextOwn seq i j → seq[j].2.regs = t.regs

end OSWitness.Machine
end
