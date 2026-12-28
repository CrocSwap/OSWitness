/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Signals
/-!
# `kill` (arm64 nr 129), `tkill` (130), `tgkill` (131): sending signals (B5, A-F9)

kernel/signal.c:3948 `kill(pid, sig)` -> :1573 `kill_something_info`: `pid > 0` one process; `pid = -1` every
process except the caller's thread group; otherwise a process group (which may include the caller). :4166
`tgkill(tgid, tid, sig)` and :4182 `tkill(tid, sig)` -> :4147 `do_tkill` -> `do_send_specific` (on Linux, ESRCH
unless the thread is found, in `tgid` for tgkill, and EINVAL for `tid <= 0` or `tgid <= 0`; the rows allow `ok 0`
keeping `K` for missing threads/wrong `tgid` and any `killErrnos` for `tid <= 0`). A signal outside `0..64` cannot
succeed (on Linux, EINVAL; the rows allow any `killErrnos`); signal 0 only checks. A sent signal is queued as
pending on the process (kill) or the thread (tkill/tgkill), or not: Linux drops it if it is ignored (`sig_ignored`,
`prepare_signal`), and the row doesn't look at the disposition. Before that, SIGCONT takes the stop signals out of
all pending sets of the process, and a stop signal takes SIGCONT out (`sigClears`), also if the new signal is then
dropped. Only while the process is ending does Linux take nothing out (kernel/signal.c:873-880). The row allows
both. Real-time queue overflow is EAGAIN. Delivery is C4's, at the next return to user. Signals sent to other
processes change nothing in this process's `K`. A positive `pid` that is the id of another thread of this process
names this process (`kill_pid_info` finds the task and signals its thread group).

The pending sets are B4's (`LinuxK.sig`, Linux/SigState.lean): signal `n` is `sigBit n`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrKill : Nat := 129
def nrTkill : Nat := 130
def nrTgkill : Nat := 131

def killErrnos : List Nat := [EACCES, EAGAIN, EINVAL, ENOENT, ENOMEM, EPERM, ESRCH]

/-- A C `int` argument, signed (`pid_t`, `int sig`). -/
def sintArg (x : BitVec 64) : Int := (x.setWidth 32).toInt

/-- `valid_signal`: the `int` read as `unsigned long` is at most 64 (0 allowed: check only). -/
def killSigOk (x : BitVec 64) : Prop := 0 ≤ sintArg x ∧ sintArg x ≤ 64

/-- `K` after `sig` is sent to this process: the shared pending set may gain `sig` (or the
kernel discards it as ignored); nothing else changes. -/
def SentProc (k k' : LinuxK) (sig : Nat) : Prop :=
  k' = k ∨ k' = withSig k { k.sig with sharedPending := k.sig.sharedPending ||| sigBit sig }

/-- `K` after `sig` is sent to thread `tid`: that thread's pending set may gain `sig`. -/
def SentThr (k k' : LinuxK) (tid sig : Nat) : Prop :=
  k' = k ∨ k' = withSig k { k.sig with
    pending := fun t => if t = tid then k.sig.pending t ||| sigBit sig else k.sig.pending t }

/-- `K` after the signals that `sig` clears have left all pending sets of the process (kernel/signal.c:884-900). -/
def clearOpposite (k : LinuxK) (sig : Nat) : LinuxK :=
  withSig k { k.sig with
    pending := fun t => k.sig.pending t &&& ~~~sigClears sig
    sharedPending := k.sig.sharedPending &&& ~~~sigClears sig }

/-- `kill` sends `sig` to this process: as `SentProc`, or the signals that `sig` clears go first. -/
def KillSentProc (k k' : LinuxK) (sig : Nat) : Prop :=
  SentProc k k' sig ∨ SentProc (clearOpposite k sig) k' sig

/-- `tkill` or `tgkill` sends `sig` to thread `tid`: as `SentThr`, or the signals that `sig` clears go first, out of
the sets of all threads. -/
def KillSentThr (k k' : LinuxK) (tid sig : Nat) : Prop :=
  SentThr k k' tid sig ∨ SentThr (clearOpposite k sig) k' tid sig

/-- The common shape: framed, no writes, no map edits; errors keep `K`. -/
def SignalCall (i : CallInput LinuxK Nat) (okK : LinuxK → Prop) (r : CallResult LinuxK) : Prop :=
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧
    match e.ret with
    | .ok v => v = 0#64 ∧ killSigOk (i.args 1) ∧ okK e.k'
    | .err n => n ∈ killErrnos ∧ e.k' = i.k

def killRow : CallRow LinuxK Nat := fun i r =>
  let pid := sintArg (i.args 0)
  let sig := sintArg (i.args 1)
  SignalCall i (fun k' =>
    if sig = 0 ∨ pid = -1 ∨ (0 < pid ∧ pid ≠ (i.k.pid : Int) ∧ pid.toNat ∉ i.k.threads) then k' = i.k
    else KillSentProc i.k k' sig.toNat) r

/-- tkill/tgkill (`do_send_specific`): `tgid = none` for tkill. -/
def threadKill (i : CallInput LinuxK Nat) (tgid : Option Int) (tid sigArg : BitVec 64)
    (r : CallResult LinuxK) : Prop :=
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧
    match e.ret with
    | .ok v => v = 0#64 ∧ killSigOk sigArg ∧ 0 < sintArg tid ∧
        if sintArg sigArg = 0 ∨ (sintArg tid).toNat ∉ i.k.threads ∨
            (∃ g, tgid = some g ∧ g ≠ (i.k.pid : Int)) then e.k' = i.k
        else KillSentThr i.k e.k' (sintArg tid).toNat (sintArg sigArg).toNat
    | .err n => n ∈ killErrnos ∧ e.k' = i.k

/-- `tkill(tid, sig)`: the thread group is not checked (`do_tkill(0, ...)`). -/
def tkillRow : CallRow LinuxK Nat := fun i r => threadKill i none (i.args 0) (i.args 1) r

def tgkillRow : CallRow LinuxK Nat := fun i r =>
  0 < sintArg (i.args 0) ∧ threadKill i (some (sintArg (i.args 0))) (i.args 1) (i.args 2) r ∨
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧
    e.k' = i.k ∧ e.ret = .err EINVAL

end OSWitness.Linux
end
