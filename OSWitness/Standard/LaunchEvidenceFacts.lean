/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.LaunchEvidence

public section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
set_option autoImplicit false
variable {vvar vdso : VA} {fa} {d : DeploymentConstraints (linuxOS vvar vdso fa)}
  {r : LaunchInputs} {s : IsaWitness.Std.State} {k : LinuxK} {tid : Nat}

theorem LaunchEvidence.fds (h : LaunchEvidence vvar vdso fa d r s k tid) (fd : Nat) :
    (k.fds fd).isSome = true ↔ fd ∈ d.launchCfg.openFds := by
  rw [h.2.1 fd, h.1.2.2.1]

theorem LaunchEvidence.limit (h : LaunchEvidence vvar vdso fa d r s k tid)
    {res soft hard : Nat} (selected : (res, soft, hard) ∈ d.launchCfg.rlimits) :
    k.rlimits res = (soft, hard) :=
  (h.2.2.1 res soft hard selected).trans (h.1.2.2.2.2 res soft hard selected)

theorem LaunchEvidence.footprint (h : LaunchEvidence vvar vdso fa d r s k tid) (va : VA) :
    (linuxOS vvar vdso fa).threads.footprint k tid va ↔
      InBuffers (d.launchCfg.footprint0 s) va :=
  h.2.2.2.2.2.1 va

theorem launch_mismatched_argv (wrong : r.argv ≠ d.launchCfg.argv) :
    ¬ LaunchEvidence vvar vdso fa d r s k tid := fun h => wrong h.1.1

theorem launch_mismatched_env (wrong : r.env ≠ d.launchCfg.env) :
    ¬ LaunchEvidence vvar vdso fa d r s k tid := fun h => wrong h.1.2.1

theorem launch_mismatched_fds (fd : Nat) (unexpected : fd ∉ d.launchCfg.openFds)
    (openFd : (k.fds fd).isSome = true) : ¬ LaunchEvidence vvar vdso fa d r s k tid :=
  fun h => unexpected ((h.fds fd).mp openFd)

end OSWitness.Standard
end
