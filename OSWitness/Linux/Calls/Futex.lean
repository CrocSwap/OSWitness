/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.FutexDefs
/-!
# `futex(uaddr, op, val, timeout, uaddr2, val3)` (arm64 nr 98; A-F7b, burn-3 V4, ledger F7)

kernel/futex/syscalls.c:188 -> :112 `do_futex`. The command is `op & FUTEX_CMD_MASK` on the
32-bit `op` (:116; `FUTEX_CMD_MASK = ~(FUTEX_PRIVATE_FLAG | FUTEX_CLOCK_REALTIME)`,
include/uapi/linux/futex.h:28). An unknown command, or `FUTEX_CLOCK_REALTIME` with a command other
than `WAIT_BITSET`, `WAIT_REQUEUE_PI` and `LOCK_PI2`, returns ENOSYS (:118-122, :158). For a command with a timeout (`futexTimed`) the timespec is read
first (:195-201), so a bad `utime` gives EFAULT/EINVAL even when the command is then ENOSYS.

Only futex declares synchronization words: `uaddr` (X0), and `uaddr2` (X4) for the commands that
take one (`REQUEUE` 3, `CMP_REQUEUE` 4, `WAKE_OP` 5, `WAIT_REQUEUE_PI` 11, `CMP_REQUEUE_PI` 12).

The row: `WAIT`/`WAIT_BITSET` (0, 9) block on `uaddr` only when the 32-bit word there equals `val`
(kernel/futex/waitwake.c `futex_wait_setup`; the word is the address-space content, which the
kernel faults in when it is not resident), otherwise fail with EAGAIN; they may also time out,
fault, or be interrupted, and complete with 0 when woken. `WAKE`/`WAKE_BITSET` (1, 10) return at
most `max val 1` woken waiters (val 0 still wakes one: waitwake.c:191-193), and only dequeue threads waiting on `uaddr` (`LinuxK.waiting`).
Neither changes memory or mappings. The other commands (requeue,
`WAKE_OP`, PI) write at most their declared words and change only the wait state.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem linuxSyncOf_futex_only {n : Nat} (h : n ≠ nrFutex) (args : Fin 6 → BitVec 64) :
    linuxSyncOf n args = [] := by
  simp [linuxSyncOf, h]

end OSWitness.Linux
end
