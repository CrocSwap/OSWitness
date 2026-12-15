/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
/-!
# `kill` (arm64 nr 129), `tkill` (130), `tgkill` (131): sending signals (B5, A-F9)

kernel/signal.c:3948 `kill(pid, sig)` -> :1573 `kill_something_info`: `pid > 0` one process;
`pid = -1` every process except the caller's thread group; otherwise a process group (which may
include the caller). :4166 `tgkill(tgid, tid, sig)` and :4182 `tkill(tid, sig)` -> :4147 `do_tkill`
-> `do_send_specific` (ESRCH unless the thread is found, in `tgid` for tgkill; `tid <= 0` or
`tgid <= 0` is EINVAL). A signal above `_NSIG` = 64 is EINVAL (`check_kill_permission`,
include/linux/signal.h:272 `valid_signal`); signal 0 only checks. A sent signal is queued as
pending on the process (kill) or the thread (tkill/tgkill), unless the kernel discards it as
ignored (`sig_ignored`, kernel/signal.c `prepare_signal`): whether it is queued is left to the
disposition (C4, B4). Real-time queue overflow is EAGAIN. Delivery is C4's, at the next return
to user. Signals sent to other processes change nothing in this process's `K`.

The pending sets are added here for B5 (B4 is idle); B4's `SignalSpec.pending` instance reads them.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrKill : Nat := 129
def nrTkill : Nat := 130
def nrTgkill : Nat := 131

def killErrnos : List Nat := [EAGAIN, EINVAL, EPERM, ESRCH]

/-- A C `int` argument. -/
def intArg (x : BitVec 64) : Int := (x.setWidth 32).toInt

/-- `valid_signal`: the `int` read as `unsigned long` is at most 64. -/
def validSig (x : BitVec 64) : Prop := 0 ≤ intArg x ∧ intArg x ≤ 64

/-- `K` after `sig` is sent to this process: only the process-pending set may gain `sig`. -/
def SentProc (k k' : LinuxK) (sig : Nat) : Prop :=
  ∃ pp, k' = { k with sigPendingProc := pp } ∧ (∀ s, pp s → k.sigPendingProc s ∨ s = sig) ∧
    (∀ s, k.sigPendingProc s → pp s)

/-- `K` after `sig` is sent to thread `tid`: only that thread's pending set may gain `sig`. -/
def SentThr (k k' : LinuxK) (tid sig : Nat) : Prop :=
  ∃ pt, k' = { k with sigPendingThr := pt } ∧
    (∀ t s, pt t s → k.sigPendingThr t s ∨ (t = tid ∧ s = sig)) ∧
    (∀ t s, k.sigPendingThr t s → pt t s)

/-- The common shape: framed, no writes, no map edits; errors keep `K`. -/
def SignalCall (i : CallInput LinuxK Nat) (okK : LinuxK → Prop) (r : CallResult LinuxK) : Prop :=
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧
    match e.ret with
    | .ok v => v = 0#64 ∧ validSig (i.args 1) ∧ okK e.k'
    | .err n => n ∈ killErrnos ∧ e.k' = i.k

def killRow : CallRow LinuxK Nat := fun i r =>
  let pid := intArg (i.args 0)
  let sig := intArg (i.args 1)
  SignalCall i (fun k' =>
    if sig = 0 ∨ pid = -1 ∨ (0 < pid ∧ pid ≠ (i.k.pid : Int)) then k' = i.k
    else SentProc i.k k' sig.toNat) r

/-- tkill/tgkill (`do_send_specific`): `tgid = none` for tkill. -/
def threadKill (i : CallInput LinuxK Nat) (tgid : Option Int) (tid sigArg : BitVec 64)
    (r : CallResult LinuxK) : Prop :=
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧
    match e.ret with
    | .ok v => v = 0#64 ∧ validSig sigArg ∧ 0 < intArg tid ∧
        if intArg sigArg = 0 ∨ (intArg tid).toNat ∉ i.k.threads ∨
            (∃ g, tgid = some g ∧ g ≠ (i.k.pid : Int)) then e.k' = i.k
        else SentThr i.k e.k' (intArg tid).toNat (intArg sigArg).toNat
    | .err n => n ∈ killErrnos ∧ e.k' = i.k

/-- `tkill(tid, sig)`: the thread group is not checked (`do_tkill(0, ...)`). -/
def tkillRow : CallRow LinuxK Nat := fun i r => threadKill i none (i.args 0) (i.args 1) r

def tgkillRow : CallRow LinuxK Nat := fun i r =>
  0 < intArg (i.args 0) ∧ threadKill i (some (intArg (i.args 0))) (i.args 1) (i.args 2) r ∨
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧
    e.k' = i.k ∧ e.ret = .err EINVAL

end OSWitness.Linux
end
