/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
/-!
# `futex` synchronization words (arm64 nr 98; A-F7b, burn-3 V4)

Only futex declares synchronization words: `uaddr` (X0), and `uaddr2` (X4) for the operations that
take one (`FUTEX_REQUEUE` 3, `FUTEX_CMP_REQUEUE` 4, `FUTEX_WAKE_OP` 5, `FUTEX_WAIT_REQUEUE_PI` 11,
`FUTEX_CMP_REQUEUE_PI` 12). The operation is `futex_op & FUTEX_CMD_MASK` (0x7f, excluding the
private/clock flags 128/256).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrFutex : Nat := 98

-- TODO(ledger F7, Phase B): decode as `op & ~0x180` (FUTEX_PRIVATE_FLAG|FUTEX_CLOCK_REALTIME),
-- the kernel's FUTEX_CMD_MASK, rather than `mod 128`.
def futexCmd (args : Fin 6 → BitVec 64) : Nat := (args 1).toNat % 128

def futexHasUaddr2 (args : Fin 6 → BitVec 64) : Bool :=
  [3, 4, 5, 11, 12].contains (futexCmd args)

/-- The synchronization words a call declares: only futex's. -/
def linuxSyncOf (n : Nat) (args : Fin 6 → BitVec 64) : List Buffer :=
  if n = nrFutex then
    ⟨args 0, 4⟩ :: (if futexHasUaddr2 args then [⟨args 4, 4⟩] else [])
  else []

theorem linuxSyncOf_futex_only {n : Nat} (h : n ≠ nrFutex) (args : Fin 6 → BitVec 64) :
    linuxSyncOf n args = [] := by
  simp [linuxSyncOf, h]

end OSWitness.Linux
end
