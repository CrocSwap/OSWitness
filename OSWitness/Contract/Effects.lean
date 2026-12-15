/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Outcome
/-!
# Effect vocabulary (DESIGN §5 C2) and the frame rule. Definitions only.

A kernel event is read through the three views of the user side. The frame rule: an event leaves
unchanged every part of `userRegs` and `userMem` its clause does not name, and changes `userMap`
only in the ranges its clause names, up to hardware AF/DBM updates.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The user-visible side of a state: its three derived views. -/
structure UserSide where
  regs : UserRegs
  map : VA → Option MapEntry
  mem : VA → Option (BitVec 8)

def userSide (s : State) : UserSide := ⟨userRegs s, userMap s, userMem s⟩

/-- A user buffer: base and length in bytes. -/
structure Buffer where
  base : VA
  len : Nat

def Buffer.Contains (b : Buffer) (va : VA) : Prop :=
  ∃ i, i < b.len ∧ va = b.base + BitVec.ofNat 64 i

def InBuffers (bs : List Buffer) (va : VA) : Prop := ∃ b ∈ bs, b.Contains va

/-- A call's return value: a result in X0, or a negative errno. -/
inductive Ret where
  | ok (v : BitVec 64)
  | err (errno : Nat)

def Ret.x0 : Ret → BitVec 64
  | .ok v => v
  | .err e => -(BitVec.ofNat 64 e)

/-- Registers after a call that returns `r`: X0 set, everything else kept. -/
def Ret.regs (r : Ret) (u : UserRegs) : UserRegs :=
  { u with gpr := fun j => if j = 0 then r.x0 else u.gpr j }

/-- Memory writes confined to `bs`. -/
def MemConfined (bs : List Buffer) (m m' : VA → Option (BitVec 8)) : Prop :=
  ∀ va, ¬ InBuffers bs va → m' va = m va

/-- Two map entries agree up to the hardware AF/dirty-state updates. -/
def SameUpToHW (e e' : MapEntry) : Prop :=
  e'.pa = e.pa ∧ e'.perms = e.perms ∧ e'.attrs = e.attrs ∧ e'.dbm = e.dbm

/-- `userMap` edits confined to `rs`, up to hardware AF/DBM updates elsewhere. -/
def MapConfined (rs : List Buffer) (m m' : VA → Option MapEntry) : Prop :=
  ∀ va, ¬ InBuffers rs va →
    (m va = none ∧ m' va = none) ∨ ∃ e e', m va = some e ∧ m' va = some e' ∧ SameUpToHW e e'

/-- How an interrupted call continues (`ERESTART*` and its signal interaction). -/
inductive RestartKind where
  | restartSys
  | restartNoIntr
  | restartNoHand
  | restartBlock

/-- The effects a completed call names: its return value, the buffers it may write and the
ranges whose mappings it may edit, and the kernel state after it. -/
structure CallEffect (K : Type) where
  ret : Ret
  writes : List Buffer
  mapEdits : List Buffer
  k' : K

/-- The frame rule for a completed call: X0 is the return, the other registers (including the
return PC) are kept, memory changes only in `writes`, mappings only in `mapEdits`. -/
def CallEffect.Framed {K : Type} (e : CallEffect K) (u u' : UserSide) : Prop :=
  u'.regs = e.ret.regs u.regs ∧ MemConfined e.writes u.mem u'.mem ∧
    MapConfined e.mapEdits u.map u'.map

end OSWitness.Contract
end
