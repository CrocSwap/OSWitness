/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
/-!
# Linux `struct rseq` (include/uapi/linux/rseq.h; A-F4, E4)

The kernel writes `cpu_id_start` (offset 0), `cpu_id` (4), `rseq_cs` (8, cleared on abort),
`node_id` (20) and `mm_cid` (24). `rseq_cs` points at `struct rseq_cs`: `start_ip` (8),
`post_commit_offset` (16), `abort_ip` (24).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- Little-endian value of `n` bytes the process reads at `va`, if all are readable. -/
def readLE (m : VA → Option (BitVec 8)) (va : VA) : Nat → Option Nat
  | 0 => some 0
  | n + 1 => do
    let b ← m va
    let rest ← readLE m (va + 1#64) n
    pure (b.toNat + 256 * rest)

/-- The registered region of a `struct rseq` at `area`. -/
def linuxRseq (area : VA) : RseqReg where
  kernelFields := [⟨area, 4⟩, ⟨area + 4#64, 4⟩, ⟨area + 8#64, 8⟩, ⟨area + 20#64, 4⟩,
    ⟨area + 24#64, 4⟩]
  critical := fun m => do
    let cs ← readLE m (area + 8#64) 8
    if cs = 0 then none else
    let csva := BitVec.ofNat 64 cs
    let start ← readLE m (csva + 8#64) 8
    let len ← readLE m (csva + 16#64) 8
    let abort ← readLE m (csva + 24#64) 8
    pure (start, len, abort)
  zeroFields := [⟨area + 8#64, 8⟩]

/-- The kernel writes only 0 to `rseq_cs` (offset 8): `rseq_ip_fixup` clears it on abort
(`kernel/rseq.c`) and no path stores another value. Over the process's content `m` before and `m'`
after a kernel update (D-SPINE-A, Doug option A; the RseqCsCleared row). -/
def RseqCsOnlyZero (area : VA) (m m' : VA → Option (BitVec 8)) : Prop :=
  readLE m' (area + 8#64) 8 = readLE m (area + 8#64) 8 ∨ readLE m' (area + 8#64) 8 = some 0

end OSWitness.Linux
end
