/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Family.Signals
/-!
# Linux signal state (C4, B4): `struct sighand_struct` actions, per-thread `blocked` and `pending`,
the process `shared_pending`, and per-thread `sigaltstack` (`include/linux/sched.h`,
`include/linux/sched/signal.h`). Signal `n` (1..64) is bit `n - 1` of a 64-bit set.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Contract
set_option autoImplicit false

/-- `current->sas_ss_sp`, `sas_ss_size`, `sas_ss_flags`. -/
structure AltStack where
  sp : BitVec 64
  size : Nat
  flags : BitVec 32

structure SigState where
  /-- `sighand->action[n - 1]`, shared by the threads of the process. -/
  action : Nat → Disposition
  /-- Each thread's `blocked` set. -/
  blocked : Nat → BitVec 64
  /-- Each thread's private `pending` set. -/
  pending : Nat → BitVec 64
  /-- The process `signal->shared_pending` set. -/
  sharedPending : BitVec 64
  altStack : Nat → AltStack

end OSWitness.Linux
end
