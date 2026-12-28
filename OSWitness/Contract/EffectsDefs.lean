/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Outcome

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

/-- `va` lies in `b` under some top byte: a byte of `b` is an alias of `va` (D4701). The program sees a
new, changed or removed page of `b` at every such address, so a map edit of `b` is an edit there too. -/
def Buffer.ContainsT (b : Buffer) (va : VA) : Prop := ∃ w, b.Contains w ∧ TagAlias w va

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
top-byte aliases (`InBuffersT`): a page-table edit for `rs` is seen at every alias (D2475).
If a call writes into a page that the program has only read so far, Linux gives it a new physical page.
Put the environment step `ContentPreserving` before the call for that (D4701). -/
def MapConfinedRes (rs : List Buffer) (m m' : VA → Option MapEntry) : Prop :=
  ∀ va, ¬ InBuffersT rs va →
    m va = none ∨ m' va = none ∨ ∃ e e', m va = some e ∧ m' va = some e' ∧ SameUpToHW e e'

/-- The frame rule for a completed call: X0 is the return, `PSTATE.SSBS` is set if `e.ssbs` is `some`, and the other
registers (including the return PC) are kept. Memory changes only in `writes` (and its top-byte aliases) and
mappings only in `mapEdits` (and its top-byte aliases), up to residency changes (a page faulted in or reclaimed) and
hardware AF/DBM map updates. The regions and the content the process owns are kept outside them (`CallOutcome`:
`RegionsConfined` and content through `stored`). Not covered: a program that has mapped the same shared memory
twice; a call that writes into one mapping changes the other, too. Not covered: buffers registered with userfaultfd
for kernel faults, where a call can wait after it has written a part (fs/userfaultfd.c:431-543). On GB10 only root
can do that (D4701). -/
def CallEffect.FramedSsbs {K : Type} (e : CallEffect K) (u u' : UserSide) : Prop :=
  u'.regs = { e.ret.regs u.regs with ssbs := e.ssbs.getD u.regs.ssbs } ∧
    MemConfinedRes e.writes u.mem u'.mem ∧ MapConfinedRes e.mapEdits u.map u'.map

/-- The strict frame, what a row that does not touch SSBS says: `FramedSsbs` with `ssbs = none`,
so the registers are exactly `e.ret.regs u.regs` (F-B7-1, D1654; clause agreed with B7). -/
def CallEffect.Framed {K : Type} (e : CallEffect K) (u u' : UserSide) : Prop :=
  e.ssbs = none ∧ e.FramedSsbs u u'

end OSWitness.Contract
end
