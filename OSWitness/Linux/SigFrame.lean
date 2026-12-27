/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Sigaltstack
/-!
# Linux signal delivery on arm64 (C4, B4; ledger F5)

`arch/arm64/kernel/signal.c` for the pinned build; see the archived frame measurements for this kernel.

**Placement** (`get_sigframe`, `:1404`): the top is `sigsp(sp)` (the alternate stack top when the
action has `SA_ONSTACK`, an alternate stack is set and the thread is not on it), the frame record
(`fp`, `lr`, 16 bytes) at `round_down(top - 16, 16)`, the `struct rt_sigframe` (4688 bytes) right
below it.

**Contents** (`setup_rt_frame` `:1537`, `setup_sigframe` `:1271`): `siginfo` (128 bytes, only with
`SA_SIGINFO`; `si_signo` stated, the rest the kernel's), then `ucontext` at 128: `uc_flags` 0,
`uc_link` 0, `uc_stack` (`__save_altstack`), `uc_sigmask` = the blocked set before delivery,
`uc_mcontext` at 304: `fault_address` (the kernel's), `regs[31]`, `sp`, `pc`, `pstate` (NZCV, DIT,
SSBS as the thread had them; other bits the kernel's), then the records at 592 (`setup_sigframe_layout`
`:1172`): FPSIMD (528 bytes: FPSR, FPCR, V0-V31), ESR (16 bytes) when the thread has a fault code,
SVE (16 bytes: header only, VL 16, flags 0; F5: GB10 has SVE, and a thread not in SVE state gets
`vq` = 0), and the terminator. GB10 has no GCS, SME, TPIDR2, FPMR or POE records. Bytes the kernel
does not write keep their content.

**Entry** (`setup_return` `:1475`): X0 = the signal, with `SA_SIGINFO` X1 = `&info` and X2 = `&uc`,
SP = the frame, X29 = the frame record, X30 = `sa_restorer` with `SA_RESTORER`, else the vDSO
`__kernel_rt_sigreturn` (vDSO + 0xa60 in the pinned image), PC = the handler. TCO is not part
of the user view.

**After** (`signal_delivered`, `kernel/signal.c`): blocked |= `sa_mask`, plus the signal unless
`SA_NODEFER`; `SA_RESETHAND` resets the handler to `SIG_DFL` (`get_signal`, `:2938`); an
`SS_AUTODISARM` alternate stack is reset; the delivered instance leaves the pending sets (a
real-time signal may stay pending when more instances are queued).

An ignored signal (`SIG_IGN`, or `SIG_DFL` with an ignore or continue default) is discarded with no
other effect; a `SIG_DFL` stop leaves the thread stopped until `SIGCONT`, then it resumes unchanged.

Frame-write failure is `frameFailsWith` (D1596). Not stated: a thread
in SVE state (full SVE record; v1 user state has no Z registers).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def saSiginfo : BitVec 64 := 0x4#64
def saOnstack : BitVec 64 := 0x08000000#64
def saRestorer : BitVec 64 := 0x04000000#64
def saNodefer : BitVec 64 := 0x40000000#64
def saResethand : BitVec 64 := 0x80000000#64

def hasFlag (d : Disposition) (f : BitVec 64) : Bool := d.flags &&& f != 0#64

/-- `sizeof(struct rt_sigframe)` and the offsets in it (measured, `b4-frame.out`). -/
def frameBytes : Nat := 4688
def ucOff : Nat := 128
def mcOff : Nat := 304
def recordsOff : Nat := 592
def fpsimdMagic : Nat := 0x46508001
def esrMagic : Nat := 0x45535201
def sveMagic : Nat := 0x53564501
/-- Offset of `__kernel_rt_sigreturn` in the pinned vDSO image (`readelf -Ws`). -/
def sigtrampOff : Nat := 0xa60

/-- `sigsp`. -/
def sigStackTop (a : AltStack) (d : Disposition) (sp : BitVec 64) : BitVec 64 :=
  if hasFlag d saOnstack = true ∧ a.size ≠ 0 ∧ onSigStack a sp = false
  then a.sp + BitVec.ofNat 64 a.size else sp

def nextFrameAt (top : BitVec 64) : BitVec 64 := (top - 16#64) &&& ~~~0xf#64
def frameAt (top : BitVec 64) : BitVec 64 := nextFrameAt top - BitVec.ofNat 64 frameBytes

/-- `sas_ss_flags(sp)`. The frame doesn't save this value but the stored flags of the stack, see `frameFields`. -/
def sasFlags (a : AltStack) (sp : BitVec 64) : BitVec 32 :=
  if a.size = 0 then ssDisable else if onSigStack a sp then ssOnstack else 0#32

/-- One field of the frame: offset, width, and value (`none`: the kernel's, not stated). -/
structure FrameField where
  off : Nat
  width : Nat
  val : Option Nat

/-- The size of a live SVE record at VL 128 (vq = 1): `round_up(SVE_SIG_CONTEXT_SIZE(1), 16)` =
`round_up(16 + 32·16 + 16·2 + 2, 16)` (`preserve_sve_context`, signal.c:414). -/
def sveLiveSize : Nat := 576

/-- The frame's fields. `esrRec`: a fault code is set, so an ESR record is written. `sveLive`: the
thread's FP state is SVE (`fp_type = FP_STATE_SVE`: an SVE instruction ran; on 7.0 a syscall keeps
the SVE format and only zeroes P/FFR (`sve_flush_live`, runtime-arch m11 case C)),
so the SVE record carries the payload: Z0..Z31 (at vq = 1, the V registers), P0..P15 and FFR
(not stated); otherwise it is the 16-byte header. Both with `vl` 16 (B4-1, burn-3).
At 152 are the stored flags of the alternate stack (`__save_altstack`, kernel/signal.c:4474), also when the
thread is on it (D4701). -/
def frameFields (sig : Nat) (d : Disposition) (r : UserRegs) (a : AltStack) (oldMask : BitVec 64)
    (esrRec sveLive : Bool) : List FrameField :=
  (if hasFlag d saSiginfo then [⟨0, 4, some sig⟩, ⟨4, 124, none⟩] else []) ++
  [⟨128, 8, some 0⟩, ⟨136, 8, some 0⟩, ⟨144, 8, some a.sp.toNat⟩,
    ⟨152, 4, some a.flags.toNat⟩, ⟨160, 8, some a.size⟩, ⟨168, 8, some oldMask.toNat⟩,
    ⟨304, 8, none⟩] ++
  (List.finRange 31).map (fun j => ⟨312 + 8 * j.val, 8, some (r.gpr j).toNat⟩) ++
  [⟨560, 8, some r.sp.toNat⟩, ⟨568, 8, some r.pc.toNat⟩, ⟨576, 8, none⟩,
    ⟨592, 4, some fpsimdMagic⟩, ⟨596, 4, some 528⟩, ⟨600, 4, some (r.fpStatus.toNat % 2 ^ 32)⟩,
    ⟨604, 4, some (r.fpControl.toNat % 2 ^ 32)⟩] ++
  (List.finRange 32).map (fun j => ⟨608 + 16 * j.val, 16, some (r.vlow j).toNat⟩) ++
  (if esrRec then [⟨1120, 4, some esrMagic⟩, ⟨1124, 4, some 16⟩, ⟨1128, 8, none⟩] else []) ++
  (let s := if esrRec then 1136 else 1120
   if sveLive then
     [⟨s, 4, some sveMagic⟩, ⟨s + 4, 4, some sveLiveSize⟩, ⟨s + 8, 2, some 16⟩,
       ⟨s + 10, 2, some 0⟩, ⟨s + 12, 4, some 0⟩] ++
     (List.finRange 32).map (fun j => ⟨s + 16 + 16 * j.val, 16, some (r.vlow j).toNat⟩) ++
     [⟨s + 528, 32, none⟩, ⟨s + 560, 2, none⟩, ⟨s + sveLiveSize, 8, some 0⟩]
   else
     [⟨s, 4, some sveMagic⟩, ⟨s + 4, 4, some 16⟩, ⟨s + 8, 2, some 16⟩, ⟨s + 10, 2, some 0⟩,
       ⟨s + 12, 4, some 0⟩, ⟨s + 16, 8, some 0⟩]) ++
  -- the frame record (`x29`, `x30`) just above the frame, at `nextFrameAt top = frame + frameBytes`
  [⟨frameBytes, 8, some (r.gpr 29).toNat⟩, ⟨frameBytes + 8, 8, some (r.gpr 30).toNat⟩]

def FrameField.Covers (f : FrameField) (base va : VA) : Prop :=
  ∃ j, j < f.width ∧ va = base + BitVec.ofNat 64 (f.off + j)

/-- The memory after the frame writes: every stated field has its value, every written byte is
present, and an address keeps its content unless it is a byte of a field under some top byte: with TBI0
(arch/arm64/mm/proc.S:503) the program reads a written byte at all its tagged addresses (D4701). -/
def FrameWritten (fs : List FrameField) (base : VA) (m m' : VA → Option (BitVec 8)) : Prop :=
  (∀ f ∈ fs, ∀ v, f.val = some v → WritesLE m' (base + BitVec.ofNat 64 f.off) f.width v) ∧
  (∀ f ∈ fs, ∀ j, j < f.width → m' (base + BitVec.ofNat 64 (f.off + j)) ≠ none) ∧
  (∀ va, (∀ f ∈ fs, ∀ w, TagAlias w va → ¬ f.Covers base w) → m' va = m va)

/-- The saved `pstate` word carries the thread's NZCV, DIT and SSBS, and is an EL0 `pstate`. -/
def PstateSaved (m' : VA → Option (BitVec 8)) (at_ : VA) (r : UserRegs) : Prop :=
  ∃ p, readLE m' at_ 8 = some p ∧
    (BitVec.ofNat 64 p).extractLsb' 31 1 = r.n ∧ (BitVec.ofNat 64 p).extractLsb' 30 1 = r.z ∧
    (BitVec.ofNat 64 p).extractLsb' 29 1 = r.c ∧ (BitVec.ofNat 64 p).extractLsb' 28 1 = r.v ∧
    (BitVec.ofNat 64 p).extractLsb' 24 1 = r.dit ∧ (BitVec.ofNat 64 p).extractLsb' 12 1 = r.ssbs ∧
    -- `setup_sigframe` saves `regs->pstate` whole: BTYPE (bits 11:10) and IL (bit 20) too
    (BitVec.ofNat 64 p).extractLsb' 10 2 = r.btype ∧ (BitVec.ofNat 64 p).extractLsb' 20 1 = r.il ∧
    -- an EL0 `pstate`: mode EL0t, DAIF clear (what `rt_sigreturn`'s `valid_user_regs` accepts)
    BitVec.ofNat 64 p &&& 0x3df#64 = 0#64

/-- The pending sets after the instance of signal `n` is taken from thread `tid`: from the private
set first, else the shared set; a real-time signal may stay pending. A fault puts its own private signal into
the queue and Linux takes that one, so the same signal sent to the process stays pending: 4 `SIGILL`, 5 `SIGTRAP`,
7 `SIGBUS`, 8 `SIGFPE`, 11 `SIGSEGV`, 31 `SIGSYS` (kernel/signal.c:668-707, 1320, D4701). -/
def Dequeued (k k' : LinuxK) (tid n : Nat) : Prop :=
  let b := sigBit n
  let priv := k.sig.pending tid
  (if priv &&& b ≠ 0#64 then
    (k'.sig.pending tid = priv &&& ~~~b ∨ (32 ≤ n ∧ k'.sig.pending tid = priv)) ∧
      k'.sig.sharedPending = k.sig.sharedPending
   else
    k'.sig.pending tid = priv ∧
      (k'.sig.sharedPending = k.sig.sharedPending &&& ~~~b ∨
        ((32 ≤ n ∨ n ∈ [4, 5, 7, 8, 11, 31]) ∧ k'.sig.sharedPending = k.sig.sharedPending))) ∧
  ∀ t, t ≠ tid → k'.sig.pending t = k.sig.pending t

/-- Everything but the signal state is unchanged. -/
def SigOnly (k k' : LinuxK) : Prop := ∃ s, k' = withSig k s

/-- What signal `n` takes out of all pending sets when it is sent: a stop signal takes SIGCONT (18), and SIGCONT takes
the stop signals 19 to 22 (kernel/signal.c:884-900). -/
def sigClears (n : Nat) : BitVec 64 :=
  if n ∈ [19, 20, 21, 22] then sigBit 18
  else if n = 18 then sigBit 19 ||| sigBit 20 ||| sigBit 21 ||| sigBit 22 else 0#64

/-- A signal `n` from outside arrives (kernel/signal.c `__send_signal_locked`), for the process (`to = none`) or for one
thread. It is added to that pending set, or Linux drops it (`added = false`), for example because it is ignored; what
it takes out goes in both cases. SIGKILL is not meant here, see `externalKillSigs`. -/
def Arrived (k k' : LinuxK) : Prop :=
  ∃ (n : Nat) (to : Option Nat) (added : Bool), 1 ≤ n ∧ n ≤ 64 ∧ n ≠ 9 ∧
    k' = withSig k { k.sig with
      pending := fun t => k.sig.pending t &&& ~~~sigClears n |||
        if added = true ∧ to = some t then sigBit n else 0#64
      sharedPending := k.sig.sharedPending &&& ~~~sigClears n |||
        if added = true ∧ to = none then sigBit n else 0#64 }

/-- The registers as the signal frame saves them. The FPCR fields LEN (bits 18:16) and STRIDE (bits 21:20) keep their
value on a Cortex-A725 and are 0 on a Cortex-X925, also in the frame, and a move to a Cortex-X925 clears them for good
(measured on GB10). `fp0` says that both are 0. Not covered: bits 28 to 31 of FPSR, which are 0 in the frame on a
Cortex-A725 (measured on GB10); here they keep their value. -/
def frameRegs (r : UserRegs) (fp0 : Bool) : UserRegs :=
  { r with fpControl := if fp0 then r.fpControl &&& ~~~0x370000#64 else r.fpControl }

@[simp] theorem frameRegs_gpr (r : UserRegs) (b : Bool) : (frameRegs r b).gpr = r.gpr := rfl
@[simp] theorem frameRegs_sp (r : UserRegs) (b : Bool) : (frameRegs r b).sp = r.sp := rfl
@[simp] theorem frameRegs_pc (r : UserRegs) (b : Bool) : (frameRegs r b).pc = r.pc := rfl
@[simp] theorem frameRegs_vlow (r : UserRegs) (b : Bool) : (frameRegs r b).vlow = r.vlow := rfl
@[simp] theorem frameRegs_fpStatus (r : UserRegs) (b : Bool) : (frameRegs r b).fpStatus = r.fpStatus := rfl

/-- Delivery of signal `n` to thread `tid` whose handler is a function: frame, entry, state. Linux clears IL here
(arch/arm64/kernel/signal.c:1611). The rule keeps it; we know no way for a program to run with IL = 1. If Linux brings a
page in, or copies one, while it writes the frame, put the step `ContentPreserving` before the entry (D4701). -/
def HandlerEntry (vdso : VA) (u : UserSide) (k : LinuxK) (tid n : Nat) (u' : UserSide)
    (k' : LinuxK) : Prop :=
  let d := k.sig.action n
  let a := k.sig.altStack tid
  let top := sigStackTop a d u.regs.sp
  let frame := frameAt top
  let next := nextFrameAt top
  let old := k.sig.blocked tid
  let tramp := if hasFlag d saRestorer then d.restorer else vdso + BitVec.ofNat 64 sigtrampOff
  ∃ esrRec sveLive fp0 : Bool,
    FrameWritten (frameFields n d (frameRegs u.regs fp0) a old esrRec sveLive) frame u.mem u'.mem ∧
    WritesLE u'.mem next 8 (u.regs.gpr 29).toNat ∧ WritesLE u'.mem (next + 8#64) 8 (u.regs.gpr 30).toNat ∧
    PstateSaved u'.mem (frame + 576#64) u.regs ∧
    u'.map = u.map ∧
    u'.regs = { u.regs with
      gpr := fun j => if j.val = 0 then BitVec.ofNat 64 n
        else if j.val = 1 ∧ hasFlag d saSiginfo then frame
        else if j.val = 2 ∧ hasFlag d saSiginfo then frame + BitVec.ofNat 64 ucOff
        else if j.val = 29 then next else if j.val = 30 then tramp else u.regs.gpr j
      sp := frame
      pc := d.handler
      -- `setup_return` (arch/arm64/kernel/signal.c:1519-1521): with BTI (GB10's cores have it),
      -- delivery is an indirect call, BTYPE := PSR_BTYPE_C = 0b10 (uapi ptrace.h:73)
      btype := 0b10#2 } ∧
    SigOnly k k' ∧ Dequeued k k' tid n ∧
    k'.sig.blocked tid = old ||| d.mask ||| (if hasFlag d saNodefer then 0#64 else sigBit n) ∧
    (∀ t, t ≠ tid → k'.sig.blocked t = k.sig.blocked t) ∧
    k'.sig.action n = (if hasFlag d saResethand then { d with handler := sigDfl } else d) ∧
    (∀ m, m ≠ n → k'.sig.action m = k.sig.action m) ∧
    k'.sig.altStack tid = (if a.flags &&& ssAutodisarm ≠ 0#32 then ⟨0#64, 0, ssDisable⟩ else a) ∧
    (∀ t, t ≠ tid → k'.sig.altStack t = k.sig.altStack t)

/-- Delivery that runs no handler: the instance is dropped (ignore), or the thread stops and later
continues; the user side is unchanged. -/
def NoHandler (u : UserSide) (k : LinuxK) (tid n : Nat) (u' : UserSide) (k' : LinuxK) : Prop :=
  u' = u ∧ SigOnly k k' ∧ Dequeued k k' tid n ∧ k'.sig.action = k.sig.action ∧
    k'.sig.blocked = k.sig.blocked ∧ k'.sig.altStack = k.sig.altStack

/-- The handler frame cannot be written (`setup_rt_frame` fails: `get_sigframe` `access_ok` or a
`__put_user` fault). What follows, `force_sigsegv(sig)` (`kernel/signal.c:1682`), is the spine's
(F11): a kill for SIGSEGV itself (`force_fatal_sig`), else a forced SIGSEGV (`force_sig`), whose
default applies when it is blocked or ignored. Without `SA_SIGINFO` Linux doesn't write the first 128
bytes (arch/arm64/kernel/signal.c:1558-1559), so they don't have to be writable (D4701). -/
def frameFailsWith (u : UserSide) (k : LinuxK) (tid : Nat) (s : Signal) : Prop :=
  let d := k.sig.action s.num
  let top := sigStackTop (k.sig.altStack tid) d u.regs.sp
  let frame := frameAt top
  d.handler ≠ sigDfl ∧ d.handler ≠ sigIgn ∧
  (∃ j, j < (top - frame).toNat ∧ (hasFlag d saSiginfo = true ∨ 128 ≤ j) ∧
    ¬ space.Allows k (frame + BitVec.ofNat 64 j) .write)

/-- F11-1 (burn-3): the user side after a failed `setup_rt_frame` for `s`: registers and mappings
as before (up to residency: a written page may be faulted in), and memory changed only at bytes of
the frame range `[frameAt top, top)` that are writable (`setup_sigframe`/`__save_altstack` use
`__put_user_error`, which records a fault and goes on), or in residency; content outside the
writable frame bytes is kept. The frame range is meant under every top byte (`InBuffersT`, D4701). -/
def frameFailWritesWith (u : UserSide) (k : LinuxK) (tid : Nat) (s : Signal) (u₁ : UserSide) : Prop :=
  let d := k.sig.action s.num
  let top := sigStackTop (k.sig.altStack tid) d u.regs.sp
  let frame := frameAt top
  u₁.regs = u.regs ∧ MapConfinedRes [] u.map u₁.map ∧
  (∀ va, u₁.mem va = u.mem va ∨ u.mem va = none ∨ u₁.mem va = none ∨
    (InBuffersT [⟨frame, (top - frame).toNat⟩] va ∧ space.Allows k va .write)) ∧
  -- content (resident or stored) is kept except at writable frame bytes (burn-3 n1): residency
  -- alone would let a byte paged back in take any value
  ∀ va, ¬ (InBuffersT [⟨frame, (top - frame).toNat⟩] va ∧ space.Allows k va .write) →
    space.content k u₁ va = space.content k u va

/-- F11: what `get_signal` did to `s` before the failed frame. It is taken off `tid`'s pending sets,
and an `SA_RESETHAND` handler is reset to `SIG_DFL` (`kernel/signal.c:2938-2939`, before
`handle_signal`; runtime-arch). A failed `setup_rt_frame` skips `signal_delivered` (`:3058`), so the
mask and alternate stack are unchanged. -/
def dequeueWith (k : LinuxK) (tid : Nat) (s : Signal) (k' : LinuxK) : Prop :=
  let d := k.sig.action s.num
  SigOnly k k' ∧ Dequeued k k' tid s.num ∧
    k'.sig.action s.num = (if hasFlag d saResethand then { d with handler := sigDfl } else d) ∧
    (∀ m, m ≠ s.num → k'.sig.action m = k.sig.action m) ∧
    k'.sig.blocked = k.sig.blocked ∧ k'.sig.altStack = k.sig.altStack

/-- Linux `deliver`, for a process whose vDSO is at `vdso`. -/
def deliverWith (vdso : VA) (u : UserSide) (k : LinuxK) (tid : Nat) (s : Signal) (u' : UserSide)
    (k' : LinuxK) : Prop :=
  let d := k.sig.action s.num
  if d.handler = sigDfl ∨ d.handler = sigIgn then NoHandler u k tid s.num u' k'
  else HandlerEntry vdso u k tid s.num u' k'

end OSWitness.Linux
end
