/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Unmodelled
public import OSWitness.Linux.Calls.Query
public import OSWitness.Linux.Kill
public import OSWitness.Linux.SigFrame
/-!
# Calls with a loose rule and one more change

Each of these calls may do everything that `unmodelledRow` allows, and after that one more thing may change:

* `munlock` (229), `munlockall` (231), `mlock2` (284): pages may no longer be locked.
* `timer_settime` (110), `timer_delete` (111): any waiting signal of any thread or the process may be lost
  (kernel/time/posix-timers.c:308, :932, :1033; kernel/signal.c:660).
* `rt_sigtimedwait` (137): any waiting signals of its thread or of the process may be taken.
* `rt_sigqueueinfo` (138): it sends any signal, perhaps to the caller's own process.

`setrlimit` (164) stands in `Calls/Query.lean`, next to `prlimit64`.

What a timer or `mq_notify` does later is a signal from outside, see `Deploy.SignalArrival`; with SIGKILL it is an
external kill.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- Pages may no longer be locked. -/
def Unlocked (_ : CallInput LinuxK Nat) (k k' : LinuxK) : Prop := k' = k ∨ k' = { k with mlockedAll := false }

/-- Waiting signals may be lost, for any thread and for the process. Linux drops the signal of a timer only when it
would deliver it. Until then `rt_sigpending` may still show it; its rule allows any answer. -/
def Lost (_ : CallInput LinuxK Nat) (k k' : LinuxK) : Prop :=
  ∃ (own : Nat → BitVec 64) (shared : BitVec 64), k' = withSig k { k.sig with
    pending := fun t => k.sig.pending t &&& own t
    sharedPending := k.sig.sharedPending &&& shared }

/-- Waiting signals of the calling thread and of the process may be taken. -/
def Taken (i : CallInput LinuxK Nat) (k k' : LinuxK) : Prop :=
  ∃ own shared : BitVec 64, k' = withSig k { k.sig with
    pending := fun t => if t = i.tid then k.sig.pending t &&& own else k.sig.pending t
    sharedPending := k.sig.sharedPending &&& shared }

/-- A signal may have been sent to this process or to one of its threads. SIGKILL (9) isn't in `Arrived`. -/
def Queued (_ : CallInput LinuxK Nat) (k k' : LinuxK) : Prop :=
  k' = k ∨ Arrived k k' ∨ SentProc k k' 9 ∨ ∃ t, SentThr k k' t 9

def unlockRow : CallRow LinuxK Nat := (unmodelledRow false).andThen Unlocked
def timerChangeRow : CallRow LinuxK Nat := (unmodelledRow false).andThen Lost
def sigtimedwaitRow : CallRow LinuxK Nat := (unmodelledRow false).andThen Taken
def sigqueueRow : CallRow LinuxK Nat := (unmodelledRow false).andThen Queued

/-- Numbers and rows of the calls in this file. -/
def afterRowList : List (Nat × CallRow LinuxK Nat) :=
  [(110, timerChangeRow), (111, timerChangeRow), (137, sigtimedwaitRow), (138, sigqueueRow), (229, unlockRow),
    (231, unlockRow), (284, unlockRow),
    (nrSetrlimit, setrlimitRow)]

end OSWitness.Linux
end
