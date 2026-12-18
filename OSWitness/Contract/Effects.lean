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

/-- `w` and `va` are top-byte aliases: they agree in bits 55..0. With TBI (Linux sets `TCR.TBI0` for
EL0), an EL0 access reads and writes the same byte at both (IsaWitness `TagInsensitive`, P11), so a
kernel write at `w` is seen at every alias of `w` (D2474/D2475). -/
def TagAlias (w va : VA) : Prop := w.toNat % 2 ^ 56 = va.toNat % 2 ^ 56

/-- The top-byte closure of `InBuffers`: some byte of `bs` is an alias of `va` (D2475). -/
def InBuffersT (bs : List Buffer) (va : VA) : Prop := ∃ w, InBuffers bs w ∧ TagAlias w va

theorem inBuffersT_of_inBuffers {bs : List Buffer} {va : VA} (h : InBuffers bs va) :
    InBuffersT bs va :=
  ⟨va, h, rfl⟩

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

/-- Memory writes confined to `bs` up to top-byte aliases (`InBuffersT`): what a kernel store to
`bs` changes in a TBI view (D2475). Weaker than `MemConfined`. -/
def MemConfinedT (bs : List Buffer) (m m' : VA → Option (BitVec 8)) : Prop :=
  ∀ va, ¬ InBuffersT bs va → m' va = m va

theorem memConfinedT_of_memConfined {bs : List Buffer} {m m' : VA → Option (BitVec 8)}
    (h : MemConfined bs m m') : MemConfinedT bs m m' :=
  fun va hv => h va (fun h' => hv (inBuffersT_of_inBuffers h'))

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
  /-- F-B7-1 (D1654): the PSTATE.SSBS the call leaves, or `none` to keep it. Linux:
  `prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, …)` (arch/arm64/kernel/proton-pack.c
  `ssbd_prctl_set`). -/
  ssbs : Option (BitVec 1) := none

/-- Memory changes outside `bs` (up to top-byte aliases, `InBuffersT`: under TBI a kernel store to
`bs` is seen at every alias, D2475) only in residency: a byte becomes or stops being resident
(`none` on one side). Its content is kept through `stored` (checked by the event, `CallOutcome`). -/
def MemConfinedRes (bs : List Buffer) (m m' : VA → Option (BitVec 8)) : Prop :=
  ∀ va, ¬ InBuffersT bs va → m' va = m va ∨ m va = none ∨ m' va = none

/-- Mapping changes outside `rs` only in residency (a page faulted in or reclaimed: present on one
side only), or in the hardware AF/DBM state of a mapping present on both sides. `rs` is closed under
top-byte aliases (`InBuffersT`): a page-table edit for `rs` is seen at every alias (D2475). -/
def MapConfinedRes (rs : List Buffer) (m m' : VA → Option MapEntry) : Prop :=
  ∀ va, ¬ InBuffersT rs va →
    m va = none ∨ m' va = none ∨ ∃ e e', m va = some e ∧ m' va = some e' ∧ SameUpToHW e e'

/-- The frame rule for a completed call: X0 is the return, the other registers (including the
return PC) are kept. Memory changes only in `writes` and mappings only in `mapEdits`, up to
residency changes during the call (a page the call touches is faulted in, or a page is
reclaimed; ledger F1, D1568). The regions and the content the process owns are kept outside them
(`CallOutcome`: `RegionsConfined` and content through `stored`). -/
def CallEffect.FramedSsbs {K : Type} (e : CallEffect K) (u u' : UserSide) : Prop :=
  u'.regs = { e.ret.regs u.regs with ssbs := e.ssbs.getD u.regs.ssbs } ∧
    MemConfinedRes e.writes u.mem u'.mem ∧ MapConfinedRes e.mapEdits u.map u'.map

/-- The strict frame, what a row that does not touch SSBS says: `FramedSsbs` with `ssbs = none`,
so the registers are exactly `e.ret.regs u.regs` (F-B7-1, D1654; clause agreed with B7). -/
def CallEffect.Framed {K : Type} (e : CallEffect K) (u u' : UserSide) : Prop :=
  e.ssbs = none ∧ e.FramedSsbs u u'

theorem CallEffect.framed_framedSsbs {K : Type} {e : CallEffect K} {u u' : UserSide}
    (h : e.Framed u u') : e.FramedSsbs u u' := h.2

/-- Under the strict frame the registers are exactly `e.ret.regs u.regs`. -/
theorem CallEffect.framed_regs {K : Type} {e : CallEffect K} {u u' : UserSide}
    (h : e.Framed u u') : u'.regs = e.ret.regs u.regs := by
  obtain ⟨hs, hr, -⟩ := h
  rw [hr, hs]; rfl

end OSWitness.Contract
end
