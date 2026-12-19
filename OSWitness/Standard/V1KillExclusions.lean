/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.KillExclusionFacts
public import OSWitness.Deploy.V1Defs
public import OSWitness.Linux.OSDefs

public section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux
set_option autoImplicit false

theorem v1Deploy_no_exclusions (O : OSContract) (path fp chip agree mt runs) :
    KillExclusionsBacked O.exits [] (v1Deploy O path fp chip agree mt runs).excludedKills :=
  noKillExclusions O.exits []

/-- Every signal on the Linux external kill list still gives a terminal
event. This is independent of handler selection for ordinary delivery. -/
theorem linux_external_event (vvar vdso : VA) (fa) (s t : IsaWitness.Std.State)
    (k : LinuxK) (tid : Nat) (sig : Signal) (listed : sig.num ∈ externalKillSigs) :
    (linuxOS vvar vdso fa).Event s t k tid
      (.terminal ((linuxOS vvar vdso fa).killedBy sig)) :=
  .inl ⟨sig, listed, rfl⟩

/-- An external kill is possible even though the deployment has no
approved decision excluding it. -/
theorem linux_no_kill_decision (k : LinuxK) :
    linuxExits.externalKill k ⟨9⟩ ∧ linuxExits.externalKill k ⟨24⟩ ∧
    linuxExits.externalKill k ⟨25⟩ ∧
    ¬ KillExclusionsBacked linuxExits [] [⟨9⟩] :=
  ⟨by change 9 ∈ externalKillSigs; decide, by change 24 ∈ externalKillSigs; decide,
    by change 25 ∈ externalKillSigs; decide,
    killExclusion_unbacked _ (.head _) (by simp)⟩

/-- Even a hypothetical decision for signal 15 cannot make it a Linux
external kill. This says nothing about a kill via another event branch. -/
theorem linux_unlisted_kill : ¬ KillExclusionsBacked linuxExits [⟨15⟩] [⟨15⟩] :=
  killExclusion_impossible _ (.head _) (fun _ => (by decide : 15 ∉ externalKillSigs))

end OSWitness.Standard
end
