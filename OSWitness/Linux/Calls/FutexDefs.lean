/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Rseq

@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrFutex : Nat := 98

/-- F7: `op & FUTEX_CMD_MASK` on the low 32 bits of X1 (the private and realtime-clock flags,
128 and 256, cleared; higher bits kept, so they make the command unknown). -/
def futexCmd (args : Fin 6 → BitVec 64) : Nat :=
  ((args 1).setWidth 32 &&& ~~~0x180#32).toNat

/-- `FUTEX_CLOCK_REALTIME` (256). -/
def futexClockRt (args : Fin 6 → BitVec 64) : Bool := (args 1).getLsbD 8

def futexHasUaddr2 (args : Fin 6 → BitVec 64) : Bool :=
  [3, 4, 5, 11, 12].contains (futexCmd args)

/-- A futex word at `a`: only when naturally aligned; an unaligned address is EINVAL before any
access (kernel/futex/core.c:565-570 `get_futex_key`). -/
def futexSyncWord (a : BitVec 64) : List Buffer := if a.toNat % 4 = 0 then [⟨a, 4⟩] else []

/-- The synchronization words a call declares: only futex's, aligned 32-bit words (`SyncOfWords`). -/
def linuxSyncOf (n : Nat) (args : Fin 6 → BitVec 64) : List Buffer :=
  if n = nrFutex then
    futexSyncWord (args 0) ++ (if futexHasUaddr2 args then futexSyncWord (args 4) else [])
  else []

/-- The commands `do_futex` dispatches (include/uapi/linux/futex.h:11-24, without the removed
`FUTEX_FD` 2). -/
def futexKnown : List Nat := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

/-- The command is dispatched: known, and the realtime clock only with the commands that take it. -/
def futexDispatched (args : Fin 6 → BitVec 64) : Prop :=
  futexCmd args ∈ futexKnown ∧ (futexClockRt args = true → futexCmd args ∈ [9, 11, 13])

/-- `futex_cmd_has_timeout` (kernel/futex/syscalls.c:160): WAIT, LOCK_PI, WAIT_BITSET,
WAIT_REQUEUE_PI, LOCK_PI2. -/
def futexTimed (args : Fin 6 → BitVec 64) : Prop := futexCmd args ∈ [0, 6, 9, 11, 13]

def futexWaitErrnos : List Nat := [EAGAIN, EFAULT, EINTR, EINVAL, ENOMEM, ETIMEDOUT]

/-- A completion that writes nothing, edits no mapping and keeps `K`. -/
def FutexQuiet (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide) : Prop :=
  e.writes = [] ∧ e.mapEdits = [] ∧ e.k' = i.k ∧ e.Framed i.user u'

open Classical in
def futexRow : CallRow LinuxK Nat := fun i r =>
  let cmd := futexCmd i.args
  let word := readLE (space.content i.k i.user) (i.args 0) 4
  let val := (i.args 2).toNat % 2 ^ 32
  if ¬ futexDispatched i.args then
    ∃ e u', r = .done e u' ∧ FutexQuiet i e u' ∧ (e.ret = .err ENOSYS ∨
      futexTimed i.args ∧ i.args 3 ≠ 0#64 ∧ (e.ret = .err EFAULT ∨ e.ret = .err EINVAL))
  else if cmd = 0 ∨ cmd = 9 then
    (r = .block (i.args 0) ∧ word = some val) ∨ (∃ kind u', r = .restart kind [] u') ∨
    ∃ e u', r = .done e u' ∧ FutexQuiet i e u' ∧
      (e.ret = .ok 0#64 ∨ ∃ n, e.ret = .err n ∧ n ∈ futexWaitErrnos ∧
        (n = EAGAIN → word ≠ some val))
  else if cmd = 1 ∨ cmd = 10 then
    ∃ e u', r = .done e u' ∧ e.writes = [] ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
      (∃ W, e.k' = { i.k with waiting := W } ∧
        ∀ t, W t ≠ i.k.waiting t → i.k.waiting t = some (i.args 0) ∧ W t = none) ∧
      ((∃ v, e.ret = .ok v ∧ v.toNat ≤ max val 1) ∨ e.ret = .err EINVAL ∨ e.ret = .err EFAULT ∨
        e.ret = .err ENOMEM)
  else
    (∃ w, r = .block w) ∨ (∃ kind u', r = .restart kind [] u') ∨
    ∃ e u', r = .done e u' ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
      (∀ b ∈ e.writes, b ∈ linuxSyncOf nrFutex i.args) ∧
      ∃ W, e.k' = { i.k with waiting := W }

end OSWitness.Linux
end
