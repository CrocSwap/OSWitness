/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Exit
/-!
# Exits: non-vacuity (A-F11). No `K` admits an `exit_group` that returns to the caller, or that
ends with a status other than the low byte of its argument.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem exitGroupRow_noReturn (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide) :
    ¬ exitGroupRow i (.done e u') := by
  intro h; cases h

theorem exitGroupRow_status (i : CallInput LinuxK Nat) (c : UInt8) (ne : c ≠ exitStatus i.args) :
    ¬ exitGroupRow i (.terminal (.exited c)) := by
  intro h; cases h; exact ne rfl

/-- `exit_group(256)` exits with status 0. -/
theorem exitStatus_256 (args : Fin 6 → BitVec 64) (h : args 0 = 256#64) : exitStatus args = 0 := by
  unfold exitStatus; rw [h]; decide

end OSWitness.Linux
end
