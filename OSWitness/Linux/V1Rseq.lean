/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Rseq
/-!
# v1 rseq: the kernel writes only `0` to `rseq_cs` (Phase C M1b' J4; D-NIGHT-1216)

`linuxRseq area` lists `rseq_cs` (offset 8) among the kernel fields, and `RseqUpdate` lets a
boundary update write any bytes there. The kernel's only stores to `rseq_cs` write `0`
(kernel/rseq.c:442-448 at registration; include/linux/rseq_entry.h:341, :346, :426, :432 on the
exit-to-user paths; runtime-arch's source list, src 7.0.0-1019.19~24.04.2).
`RseqCsCleared area u u'` states that for one update: `rseq_cs` is unchanged or `0`.

This is a source-class fact recorded in the ledger, not proved here. The function-card join (J4)
uses it to keep `rseq_cs = 0` across kernel events, so the critical-section check
(`linuxRseq.critical`) finds no section and an rseq update keeps the registers. `Linux/Rseq.lean`
is spine-locked, so this is a separate clause rather than a refinement of `linuxRseq`.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- One kernel update of the rseq area at `area` leaves `rseq_cs` unchanged or writes `0`. -/
def RseqCsCleared (area : VA) (u u' : UserSide) : Prop :=
  readLE u'.mem (area + 8#64) 8 = readLE u.mem (area + 8#64) 8 ∨
    readLE u'.mem (area + 8#64) 8 = some 0

/-- With `rseq_cs = 0`, the region names no critical section. -/
theorem linuxRseq_critical_none (area : VA) (m : VA → Option (BitVec 8))
    (h : readLE m (area + 8#64) 8 = some 0) : (linuxRseq area).critical m = none := by
  simp [linuxRseq, h]

end OSWitness.Linux
end
