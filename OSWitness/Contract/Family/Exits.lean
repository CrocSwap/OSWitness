/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Row
/-!
# Clause family C8. Exits and observable output. Definitions only (spine split, D1563).
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-! ## C8. Exits and observable output -/

structure ExitSpec (K : Type) where
  /-- External kills that can end the process at any point (A-F9): the OOM killer's SIGKILL,
  SIGXCPU and SIGXFSZ from rlimits. -/
  externalKill : K → Signal → Prop
  /-- Observable output (D1542): the ordered bytes written to stdout and stderr. -/
  stdout : K → List (BitVec 8)
  stderr : K → List (BitVec 8)
  /-- The call numbers that may append output (`write`, `writev`, ...): every other event keeps
  it (`Contract.event_output_kept`). -/
  outputCalls : List Nat

end OSWitness.Contract
end
