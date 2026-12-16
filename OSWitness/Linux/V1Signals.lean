/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Signals
public import OSWitness.Linux.State
/-!
# v1 signal mask (Doug D1759; Phase C M1b' J4)

`AllBlockableBlocked k tid`: thread `tid` blocks every blockable signal; only SIGKILL and SIGSTOP
(`unblockable`) stay unblocked (mask `fffffffffffbfeff`). The v1 signer sets this mask in its
pre-seal start-up and never unblocks. That is a deployment fact recorded with evidence in the
ledger (m14 strace mask and the m13 call graph), not proved here. The function-card join (M1b')
cites it to exclude signal delivery during a call: SIGKILL ends the run, and SIGSTOP/SIGCONT resume
silently.
-/
@[expose] public section
namespace OSWitness.Linux
set_option autoImplicit false

/-- Every blockable signal is blocked for thread `tid` (D1759). -/
def AllBlockableBlocked (k : LinuxK) (tid : Nat) : Prop :=
  k.sig.blocked tid = ~~~unblockable

theorem allBlockableBlocked_mask : (~~~unblockable : BitVec 64) = 0xfffffffffffbfeff#64 := by
  decide +kernel

end OSWitness.Linux
end
