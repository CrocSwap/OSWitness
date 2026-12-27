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
  ⟨h.2.1.2.1, h.2.1.2.2.1⟩

/-- Reviewer-3 B5-M1: the Linux launch gives the spine's launch shape (`LaunchShape`: `ResumeBase`,
BTYPE 0, DIT = `launchDit`, SSBS allowed by `launchSsbs`, the PAC keys `K` records). -/
theorem linuxLaunch_shape (s : State) (k : LinuxK) (tid : Nat) (h : linuxLaunch.init s k tid) :
    ResumeBase s ∧ s.regs.PSTATE.BTYPE = 0#2 ∧ s.regs.PSTATE.DIT = linuxLaunch.launchDit ∧
      linuxLaunch.launchSsbs s.regs.PSTATE.SSBS ∧ pacKeysOf s = k.pacKeys tid :=
  h.2.2

end OSWitness.Linux
end
