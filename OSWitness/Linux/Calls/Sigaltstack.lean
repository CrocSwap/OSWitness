/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Signals
/-!
# `sigaltstack(uss, uoss)` (arm64 nr 132)

`kernel/signal.c:4445` and `do_sigaltstack`. `stack_t` (`include/uapi/asm-generic/signal.h:85`) is `ss_sp` (0, 8
bytes), `ss_flags` (8, 4 bytes, then 4 bytes of padding), `ss_size` (16, 8 bytes). An unreadable or out-of-range
`uss` allows `EFAULT` (forcing it only if `readLE` is `none`). With `uss`: running on the current alternate stack
(`on_sig_stack(sp)`, never with `SS_AUTODISARM`) is `EPERM`; a mode (flags without `SS_AUTODISARM`) other than 0,
`SS_ONSTACK` (1), `SS_DISABLE` (2) is `EINVAL`; a request equal to the current stack succeeds unchanged;
`SS_DISABLE` clears sp and size; otherwise a size below `MINSIGSTKSZ` = 5120
(`arch/arm64/include/uapi/asm/signal.h:23`) is `ENOMEM` (this build has no `CONFIG_DYNAMIC_SIGFRAME`, so
`sigaltstack_size_valid` is true). The old stack, read before the change (flags = `SS_DISABLE` if size 0, else
`SS_ONSTACK` if on it, else 0; or'd with the stored `SS_AUTODISARM`, with 4 zero padding bytes), goes to `uoss` on
`ok 0`; any non-null `uoss` also allows `EFAULT` with the change made and `uoss` in `writes`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrSigaltstack : Nat := 132
def ssOnstack : BitVec 32 := 1#32
def ssDisable : BitVec 32 := 2#32
def ssAutodisarm : BitVec 32 := 0x80000000#32
def minSigStkSz : Nat := 5120

/-- `on_sig_stack(sp)`. -/
def onSigStack (a : AltStack) (sp : BitVec 64) : Bool :=
  a.flags &&& ssAutodisarm == 0#32 && a.sp.toNat < sp.toNat && sp.toNat - a.sp.toNat ≤ a.size

/-- `ss_flags` as `do_sigaltstack` reports it. -/
def reportedFlags (a : AltStack) (sp : BitVec 64) : BitVec 32 :=
  (if a.size = 0 then ssDisable else if onSigStack a sp then ssOnstack else 0#32) |||
    (a.flags &&& ssAutodisarm)

def setAltStack (k : LinuxK) (tid : Nat) (a : AltStack) : LinuxK :=
  withSig k { k.sig with altStack := fun t => if t = tid then a else k.sig.altStack t }

/-- The request `(sp, flags, size)` applied to `cur`: `.inl errno` for an error, `.inr stack` on success. -/
def altStackUpdate (cur : AltStack) (usp : BitVec 64) (sp : BitVec 64) (flags : BitVec 32)
    (size : Nat) : Nat ⊕ AltStack :=
  let mode := flags &&& ~~~ssAutodisarm
  if onSigStack cur usp then .inl EPERM
  else if mode ≠ 0#32 ∧ mode ≠ ssOnstack ∧ mode ≠ ssDisable then .inl EINVAL
  else if cur.sp = sp ∧ cur.size = size ∧ cur.flags = flags then .inr cur
  else if mode = ssDisable then .inr ⟨0#64, 0, flags⟩
  else if size < minSigStkSz then .inl ENOMEM
  else .inr ⟨sp, size, flags⟩

def sigaltstackRow : CallRow LinuxK Nat := fun i r =>
  -- `EFAULT` also if the program may not read the bytes, or for an address above the user range, for example a
  -- tagged one (arch/arm64/include/asm/uaccess.h:38-50, D4701). A readable buffer: `B4Witness.sigaltstackRow_exact`.
  let uss := i.args 0
  let uoss := i.args 1
  let mem := space.content i.k i.user
  let cur := i.k.sig.altStack i.tid
  let usp := i.user.regs.sp
  ∃ e u', r = .done e u' ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    ((uss ≠ 0#64 ∧ (readLE mem uss 24 = none ∨ 2 ^ 48 < uss.toNat + 24 ∨
          ∃ j < 24, ¬ space.Allows i.k (uss + BitVec.ofNat 64 j) .read) ∧
        e.ret = .err EFAULT ∧ e.writes = [] ∧ e.k' = i.k) ∨
     (uss ≠ 0#64 ∧ readLE mem uss 24 ≠ none ∧
        ∃ sp fl sz err, readLE mem uss 8 = some sp ∧ readLE mem (uss + 8#64) 4 = some fl ∧
          readLE mem (uss + 16#64) 8 = some sz ∧
          altStackUpdate cur usp (BitVec.ofNat 64 sp) (BitVec.ofNat 32 fl) sz = .inl err ∧
          e.ret = .err err ∧ e.writes = [] ∧ e.k' = i.k) ∨
     (∃ new : AltStack,
        (uss = 0#64 ∧ new = cur ∨
          uss ≠ 0#64 ∧ readLE mem uss 24 ≠ none ∧
          ∃ sp fl sz, readLE mem uss 8 = some sp ∧ readLE mem (uss + 8#64) 4 = some fl ∧
            readLE mem (uss + 16#64) 8 = some sz ∧
            altStackUpdate cur usp (BitVec.ofNat 64 sp) (BitVec.ofNat 32 fl) sz = .inr new) ∧
        e.k' = setAltStack i.k i.tid new ∧
        (uoss = 0#64 ∧ e.writes = [] ∧ e.ret = .ok 0#64 ∨
          uoss ≠ 0#64 ∧ e.writes = [⟨uoss, 24⟩] ∧
            (e.ret = .ok 0#64 ∧ WritesLE (space.content e.k' u') uoss 8 cur.sp.toNat ∧
                WritesLE (space.content e.k' u') (uoss + 8#64) 8 (reportedFlags cur usp).toNat ∧
                WritesLE (space.content e.k' u') (uoss + 16#64) 8 cur.size ∨
              e.ret = .err EFAULT))))

end OSWitness.Linux
end
