/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.ExitTid
/-!
# `set_robust_list`: non-vacuity (A-F11). No `K` admits success with a length other than 24.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem setRobustListRow_len (i : CallInput LinuxK Nat) (k' : LinuxK) (u' : UserSide)
    (bad : (i.args 1).toNat ≠ robustListHeadSize) :
    ¬ setRobustListRow i (plainDone (.ok 0#64) k' u') := by
  rintro ⟨u'', ⟨good, -⟩ | ⟨-, hr, -⟩⟩
  · exact bad good
  · cases hr

end OSWitness.Linux
end
