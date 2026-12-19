/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.LaunchInputs
public import OSWitness.Deploy.Premise
public import OSWitness.Standard.LaunchCfg
public import OSWitness.Linux.OSDefs

@[expose] public section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
set_option autoImplicit false

/-- One Linux launch, with the same record for the kernel, readback and
footprint. The actual exec inputs and image identity are external evidence.
This does not decode the initial user stack or assert a run occurred. -/
def LaunchEvidence (vvar vdso : VA) (fa)
    (d : DeploymentConstraints (linuxOS vvar vdso fa))
    (readback : LaunchInputs) (s : IsaWitness.Std.State) (k : LinuxK) (tid : Nat) : Prop :=
  readback.Matches d.launchCfg ∧
  (∀ fd, (k.fds fd).isSome = true ↔ fd ∈ readback.openFds) ∧
  (∀ r soft hard, (r, soft, hard) ∈ d.launchCfg.rlimits → k.rlimits r = readback.limits r) ∧
  LaunchCfgK d.launchCfg k tid ∧
  (linuxOS vvar vdso fa).launch.init s k tid ∧
  LaunchGroundAt (linuxOS vvar vdso fa) d s k tid

end OSWitness.Standard
end
