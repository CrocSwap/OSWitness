/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Signals
/-!
# `rt_sigaction(sig, act, oact, sigsetsize)` (arm64 nr 134)

`kernel/signal.c:4628` `SYSCALL_DEFINE4(rt_sigaction)`, `:do_sigaction`. In order: `sigsetsize` ≠ 8 is `EINVAL`; an
unreadable or out-of-range `act` (32 bytes: handler, flags, restorer, mask; `include/linux/signal_types.h:37`)
allows `EFAULT` (and forces it if `readLE` is `none`); an invalid `sig`, a new action for SIGKILL or SIGSTOP, or a
current action with `SA_IMMUTABLE` allows `EINVAL`. Otherwise the old action is saved, the new one installed with
its flags cut to `UAPI_SA_FLAGS` and SIGKILL/SIGSTOP removed from its mask, and if the new handler ignores the
signal its pending instances are discarded in every thread and in the shared set. Then, when `oact` is non-null,
either `ok 0` writes the old action (flags cut to `UAPI_SA_FLAGS`) to `oact`, or `EFAULT` is allowed with the new
action installed and `oact` in `writes`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrRtSigaction : Nat := 134

/-- The action `act` holds, as `do_sigaction` installs it. -/
def dispOf (h f r m : Nat) : Disposition :=
  ⟨BitVec.ofNat 64 h, BitVec.ofNat 64 f &&& uapiSaFlags, BitVec.ofNat 64 m &&& ~~~unblockable,
    BitVec.ofNat 64 r⟩

/-- `do_sigaction`'s update for signal `n` and new action `d`. -/
def installAction (k : LinuxK) (n : Nat) (d : Disposition) : LinuxK :=
  let act := fun m => if m = n then d else k.sig.action m
  if handlerIgnored d n then
    withSig k { k.sig with
      action := act
      pending := fun t => k.sig.pending t &&& ~~~(sigBit n)
      sharedPending := k.sig.sharedPending &&& ~~~(sigBit n) }
  else withSig k { k.sig with action := act }

/-- The 32 bytes written to `oact`. -/
def WritesAction (m : VA → Option (BitVec 8)) (va : VA) (d : Disposition) : Prop :=
  WritesLE m va 8 d.handler.toNat ∧ WritesLE m (va + 8#64) 8 (d.flags &&& uapiSaFlags).toNat ∧
    WritesLE m (va + 16#64) 8 d.restorer.toNat ∧ WritesLE m (va + 24#64) 8 d.mask.toNat

def sigactionRow : CallRow LinuxK Nat := fun i r =>
  -- `EFAULT` also if the program may not read the bytes, or for an address above the user range, for example a
  -- tagged one (arch/arm64/include/asm/uaccess.h:38-50, D4701). A readable buffer: `B4Witness.sigactionRow_exact`.
  let n := intArg (i.args 0)
  let act := i.args 1
  let oact := i.args 2
  let mem := space.content i.k i.user
  let old := i.k.sig.action n
  ∃ e u', r = .done e u' ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    (((i.args 3).toNat ≠ 8 ∧ e.ret = .err EINVAL ∧ e.writes = [] ∧ e.k' = i.k) ∨
     ((i.args 3).toNat = 8 ∧ act ≠ 0#64 ∧ (readLE mem act 32 = none ∨ 2 ^ 48 < act.toNat + 32 ∨
          ∃ j < 32, ¬ space.Allows i.k (act + BitVec.ofNat 64 j) .read) ∧
        e.ret = .err EFAULT ∧ e.writes = [] ∧ e.k' = i.k) ∨
     ((i.args 3).toNat = 8 ∧ (act = 0#64 ∨ readLE mem act 32 ≠ none) ∧
        (validSig n = false ∨ (act ≠ 0#64 ∧ kernelOnly n = true) ∨
          old.flags &&& saImmutable ≠ 0#64) ∧
        e.ret = .err EINVAL ∧ e.writes = [] ∧ e.k' = i.k) ∨
     ((i.args 3).toNat = 8 ∧ validSig n = true ∧ ¬ (act ≠ 0#64 ∧ kernelOnly n = true) ∧
        old.flags &&& saImmutable = 0#64 ∧
        (act = 0#64 ∧ e.k' = i.k ∨
          ∃ h f rs m, readLE mem act 8 = some h ∧ readLE mem (act + 8#64) 8 = some f ∧
            readLE mem (act + 16#64) 8 = some rs ∧ readLE mem (act + 24#64) 8 = some m ∧
            e.k' = installAction i.k n (dispOf h f rs m)) ∧
        (oact = 0#64 ∧ e.writes = [] ∧ e.ret = .ok 0#64 ∨
          oact ≠ 0#64 ∧ e.writes = [⟨oact, 32⟩] ∧
            (e.ret = .ok 0#64 ∧ WritesAction (space.content e.k' u') oact old ∨
              e.ret = .err EFAULT))))

end OSWitness.Linux
end
