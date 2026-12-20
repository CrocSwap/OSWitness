/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SealStep
public import IsaWitness.Cycle.Interface.UserMemFetch

/-! The quiet interruption profile of a function call. F is the work set,
including the caller's frame, closed under top-byte aliases by the caller.
The control predicate is fixed by the machine profile before any execution.
No property of a completed call occurs in these clauses. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.EntryY
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Standard.V1ProcessFrame (Source Local)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
set_option autoImplicit false

def Closed (F : VA → Prop) : Prop := ∀ v w, F v → TagAlias v w → F w

def logicalByte (k : LinuxK) (s : State) (v : VA) :=
  space.content k (userSide s) v

/-- The exception cycle belongs to the user up to its actual handoff. -/
def handoffState (st : RunStep) (o : Source) : State :=
  match o with
  | .entry t => t
  | _ => st.pre

structure Same (F : VA → Prop) (k : LinuxK) (s : State) (l : LinuxK) (t : State) : Prop where
  regs : userRegs s = userRegs t
  bytes : ∀ v, F v → logicalByte k s v = logicalByte l t v

/-- Physical addresses observed through the three EL0 views. -/
def translated (s : State) (v : VA) (p : Nat) : Prop :=
  el0ReadPA? s v = some p ∨ IsaWitness.Std.Leak.el0WritePA? s v = some p ∨
    el0FetchPA? s v = some p

/-- The entry observation uses pre-entry translations even on a fault. -/
def entryDelta (s t : State) (v : VA) : Prop :=
  ∃ p, translated s v p ∧ s.mem.get? p ≠ t.mem.get? p

def delta (st : RunStep) (o : Source) (v : VA) : Prop :=
  v.getLsbD 55 = false ∧ match o with
    | .user => userMem st.pre v ≠ userMem st.post v
    | .entry t => entryDelta st.pre t v
    | _ => False

/-- Only successful translations are constrained. The same physical frame
need not recur at the next step. A descriptor update cannot touch an
observed data byte, even outside F. -/
structure AccessOK (F : VA → Prop) (k : LinuxK) (s : State) : Prop where
  read : ∀ v p, F v → el0ReadPA? s v = some p →
    space.Allows k v .read ∧ userMem s v = s.mem.get? p
  fetch : ∀ v p, F v → el0FetchPA? s v = some p → space.Allows k v .exec
  write : ∀ v p, F v → IsaWitness.Std.Leak.el0WritePA? s v = some p → space.Allows k v .write
  ram : ∀ v p, F v → translated s v p →
    IsaWitness.Std.Cycle.BackedRam s p ∧ logicalByte k s v = s.mem.get? p ∧
    ∃ m, userMap s v = some m ∧ m.pa = p ∧ m.attrs.device = false
  aliases : ∀ (v w : VA) p, (F v ∨ F w) → IsaWitness.Std.Leak.el0WritePA? s v = some p →
    w.getLsbD 55 = false → translated s w p → TagAlias v w
  tags : ∀ v w p q, F v → TagAlias v w → translated s v p → translated s w q → p = q
  tables : ∀ (v : VA) p, v.getLsbD 55 = false → translated s v p →
    ∀ y c, cfgAt s y = some c → ∀ a : Access,
      ∀ d ∈ (translate c (memOf s) a y).reads, ∀ i < 8, p ≠ d + i

/-- At EL0 the profile covers instruction-relevant hidden controls. Away
from EL0 the actual continuation is parked in this thread's kernel slot. -/
def Config (F : VA → Prop) (tid : Nat) (controls : State → Prop)
    (k : LinuxK) (s : State) : Prop :=
  if s.regs.PSTATE.EL = 0#2 then controls s ∧ AccessOK F k s
  else k.saved tid = some (userRegs s)

/-- Exactly the three projections consumed by committed-instruction transfer. -/
structure Restores (F : VA → Prop) (C : LinuxK → State → Prop)
    (k : LinuxK) (st : RunStep) (o : Source) (l : LinuxK) : Prop where
  kept : Same F k (handoffState st o) l st.post
  wake : ∀ a b, o = .wake a b → a = b ∧ a = userRegs st.pre
  config : C l st.post

/-- A return from the kernel has an ERET endpoint. Environment actions
at EL0 are not themselves returns. -/
def ReturnedBy (real : Type) [SailReal real] (st : RunStep) (o : Source) : Prop :=
  match o with
  | .entry _ | .wake _ _ => st.post.regs.PSTATE.EL = 0#2 → ∃ u, Resume real u st.post
  | _ => True

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
  (real : Type) [SailReal real] (D : DeploymentConstraints (linuxOS vvar vdso fa))
  (tidOf : Nat → Nat) (main : Nat)

/-- The profile is for non-syscall, non-emulated interruptions only. The
caller proves coverage of its instruction fragment independently. -/
def Interrupt (k : LinuxK) (st : RunStep) (o : Source) : Prop :=
  match o with
  | .user => False
  | .entry t => ¬ SvcEntry st.pre t ∧
      ¬ (linuxOS vvar vdso fa).faults.classify (entryOf st.pre t) k (tidOf st.n) .emulated
  | _ => True

structure Atomic (F : VA → Prop) (controls : State → Prop)
    (k : LinuxK) (st : RunStep) (o : Source) (l : LinuxK) : Prop where
  closed : Closed F
  action : SealStep.AtomicAction vvar vdso fa real D tidOf main k l st
  source : Local vvar vdso fa real D tidOf k l st o
  interrupt : Interrupt vvar vdso fa tidOf k st o
  regions : ∀ v, F v → l.regions v = k.regions v
  returned : ReturnedBy real st o
  restores : Restores F (Config F (tidOf main) controls) k st o l

end OSWitness.Standard.EntryY
end
