/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Write
public import OSWitness.Contract.Event
/-!
# The call number is X8 modulo 2^32 (Doug D2191, reviewer-2 MED)

arm64 dispatches on the low 32 bits of X8: `el0_svc_common` passes `regs->regs[8]` as an `int scno`
(arch/arm64/kernel/syscall.c), and seccomp reports the same truncated value in `seccomp_data.nr`.
`callNr` (Contract/Event.lean) is therefore `(gpr 8).toNat % 2^32`.

Plant: with X8 = 2^32 + 64, the call is `write` (64), not an unknown number.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- X8 = 2^32 + 64 dispatches as `write`. -/
theorem callNr_x8_high_is_write (u : UserSide) (h : u.regs.gpr 8 = BitVec.ofNat 64 (2 ^ 32 + 64)) :
    callNr u = nrWrite := by
  simp only [callNr, h]
  decide

end OSWitness.Linux
end
