/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.FutexDefs
/-!
# `futex(uaddr, op, val, timeout, uaddr2, val3)` (arm64 nr 98; A-F7b, burn-3 V4, ledger F7)

kernel/futex/syscalls.c:188 -> :112 `do_futex`. The command is `op & FUTEX_CMD_MASK` on the 32-bit `op` (:116;
`FUTEX_CMD_MASK = ~(FUTEX_PRIVATE_FLAG | FUTEX_CLOCK_REALTIME)`, include/uapi/linux/futex.h:28). An unknown command,
or `FUTEX_CLOCK_REALTIME` with a command other than `WAIT_BITSET`, `WAIT_REQUEUE_PI` and `LOCK_PI2`, returns ENOSYS
(:118-122, :158). For a command with a timeout (`futexTimed`) and non-null `utime` (:195-201), the row also allows
EFAULT or EINVAL even when the command is then ENOSYS.

Only futex declares synchronization words: 4-byte-aligned `uaddr` (X0), and 4-byte-aligned `uaddr2` (X4) for
commands that take one (3, 4, 5, 11, 12).

The row: `WAIT`/`WAIT_BITSET` (0, 9) block on `uaddr` only when the 32-bit word there equals `val`
(kernel/futex/waitwake.c `futex_wait_setup`; the word is the address-space content, which the kernel faults in when
it is not resident) and return `EAGAIN` only when it does not; in either case they may restart, complete with 0, or
fail with `EFAULT`, `EINTR`, `EINVAL`, `ENOMEM`, or `ETIMEDOUT`. `WAKE`/`WAKE_BITSET` (1, 10) return at most
`max val 1` woken waiters (val 0 still wakes one: waitwake.c:191-193) or an error (`EINVAL`, `EFAULT`, `ENOMEM`),
and only dequeue threads waiting on `uaddr` (`LinuxK.waiting`), without tying the returned count to the number
dequeued. Neither changes memory or mappings. The other commands (requeue, `WAKE_OP`, PI) write at most their
declared words and change only the wait state.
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
