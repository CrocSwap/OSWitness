/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.OSDefs

@[expose] public section
namespace OSWitness.Standard.V1ProcessFrame
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
set_option autoImplicit false

/-- The parts of a process record needed to keep applying its syscall filter and
exclude thread creation. Other fields, including saved registers, can change. -/
def Frame (k l : LinuxK) : Prop :=
  l.threads = k.threads ∧ l.seccompFilters = k.seccompFilters ∧
    l.seccompStrict = k.seccompStrict

/-- Signal return has its own dispatch. For a table lookup only a completed
result carries a new kernel record. A missing row takes the ENOSYS path. -/
def RowOK (n : Nat) : Prop :=
  n ≠ nrRtSigreturn ∧
    ∀ row, linuxRow n = some row → ∀ i e u, row i (.done e u) → Frame i.k e.k'

/-- Check the effective decision, including the empty-filter case. The bound
is the width of the actual AArch64 syscall number supplied by callNr. -/
def Policy (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (filters : List (List Nat)) : Prop :=
  ∀ k : LinuxK, k.seccompFilters = filters → k.seccompStrict = false →
    ∀ n : Nat, n < 2^32 → ∀ args,
      (linuxSeccomp fa k n args = .allow ∨ linuxSeccomp fa k n args = .log) → RowOK n

end OSWitness.Standard.V1ProcessFrame
end
