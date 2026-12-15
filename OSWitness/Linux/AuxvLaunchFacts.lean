/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.AuxvLaunch
/-!
# Launch: non-vacuity (A-F11) and the output law. No `K` admits a launch with a nonzero X0, or with
output already written; every launch satisfies `LaunchOutputEmpty` for `linuxExits`.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

theorem linuxLaunch_x0 (s : State) (k : LinuxK) (tid : Nat) (nz : (userRegs s).gpr 0 ≠ 0#64) :
    ¬ linuxLaunch.init s k tid := fun h => nz (h.1.1 0)

theorem linuxLaunch_outputEmpty (s : State) (k : LinuxK) (tid : Nat)
    (h : linuxLaunch.init s k tid) : linuxExits.stdout k = [] ∧ linuxExits.stderr k = [] :=
  ⟨h.2.2.1, h.2.2.2.1⟩

end OSWitness.Linux
end
