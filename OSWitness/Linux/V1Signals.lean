/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.V1SignalsDefs
/-!
# v1 signal mask (Doug D1759; Phase C M1b' J4)

`AllBlockableBlocked k tid`: thread `tid` blocks every blockable signal; only SIGKILL and SIGSTOP
(`unblockable`) stay unblocked (mask `fffffffffffbfeff`). The deployment must establish this mask for each relevant thread.
SIGKILL ends the run, and SIGSTOP/SIGCONT resume silently.

Caveat (runtime-arch; signal.c:1294-1311): a forced synchronous fault on a blocked signal unblocks
it and resets it to SIG_DFL, so a fault in the call delivers a fatal SIGSEGV/SIGBUS whatever the
mask, if no other fault signal is already queued for the thread. If one is, Linux 7.0.0-1019 takes
that one first although it is blocked, and its handler can run (kernel/signal.c:683-690; repaired by
Linux commit 4bd3a0e8e53d, which that kernel does not have). The card's precondition (readable,
executable) excludes such faults, and a fatal signal ends the run.
-/
@[expose] public section
namespace OSWitness.Linux
set_option autoImplicit false

theorem allBlockableBlocked_mask : (~~~unblockable : BitVec 64) = 0xfffffffffffbfeff#64 := by
  decide +kernel

end OSWitness.Linux
end
