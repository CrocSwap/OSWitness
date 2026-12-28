/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Signals
/-!
# `rt_sigprocmask(how, set, oset, sigsetsize)` (arm64 nr 135)

`kernel/signal.c:3317`. `sigsetsize` ≠ 8 is `EINVAL`. With `set`: unreadable or out-of-range allows `EFAULT`
(forcing it only if `readLE` is `none`); SIGKILL and SIGSTOP are removed (`:3332`); `how` other than `SIG_BLOCK`
(0), `SIG_UNBLOCK` (1), `SIG_SETMASK` (2) allows `EINVAL` (`sigprocmask`). When `oset` is non-null, `ok 0` writes
the old mask there, or `EFAULT` is allowed with the new mask in place and `oset` in `writes`. Only the calling
thread's mask changes.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrRtSigprocmask : Nat := 135

/-- `sigprocmask(how, set)`: the new blocked set, if `how` is valid. -/
def newMask (how : Nat) (old set : BitVec 64) : Option (BitVec 64) :=
  let s := set &&& ~~~unblockable
  if how = 0 then some (old ||| s)
  else if how = 1 then some (old &&& ~~~s)
  else if how = 2 then some s
  else none

def setBlocked (k : LinuxK) (tid : Nat) (b : BitVec 64) : LinuxK :=
  withSig k { k.sig with blocked := fun t => if t = tid then b else k.sig.blocked t }

def sigprocmaskRow : CallRow LinuxK Nat := fun i r =>
  -- `EFAULT` also if the program may not read the bytes, or for an address above the user range, for example a
  -- tagged one (arch/arm64/include/asm/uaccess.h:38-50, D4701). A readable buffer: `B4Witness.sigprocmaskRow_exact`.
  let how := intArg (i.args 0)
  let set := i.args 1
  let oset := i.args 2
  let mem := space.content i.k i.user
  let old := i.k.sig.blocked i.tid
  ∃ e u', r = .done e u' ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    (((i.args 3).toNat ≠ 8 ∧ e.ret = .err EINVAL ∧ e.writes = [] ∧ e.k' = i.k) ∨
     ((i.args 3).toNat = 8 ∧ set ≠ 0#64 ∧ (readLE mem set 8 = none ∨ 2 ^ 48 < set.toNat + 8 ∨
          ∃ j < 8, ¬ space.Allows i.k (set + BitVec.ofNat 64 j) .read) ∧
        e.ret = .err EFAULT ∧ e.writes = [] ∧ e.k' = i.k) ∨
     ((i.args 3).toNat = 8 ∧ set ≠ 0#64 ∧ (∃ v, readLE mem set 8 = some v ∧
        newMask how old (BitVec.ofNat 64 v) = none) ∧
        e.ret = .err EINVAL ∧ e.writes = [] ∧ e.k' = i.k) ∨
     ((i.args 3).toNat = 8 ∧
        (set = 0#64 ∧ e.k' = i.k ∨
          ∃ v b, readLE mem set 8 = some v ∧ newMask how old (BitVec.ofNat 64 v) = some b ∧
            e.k' = setBlocked i.k i.tid b) ∧
        (oset = 0#64 ∧ e.writes = [] ∧ e.ret = .ok 0#64 ∨
          oset ≠ 0#64 ∧ e.writes = [⟨oset, 8⟩] ∧
            (e.ret = .ok 0#64 ∧ WritesLE (space.content e.k' u') oset 8 old.toNat ∨
              e.ret = .err EFAULT))))

end OSWitness.Linux
end
