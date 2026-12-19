/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.KillExclusions

public section
namespace OSWitness.Deploy
open OSWitness.Contract
set_option autoImplicit false
variable {K : Type} {exits : ExitSpec K} {approved excluded : List Signal} {sig : Signal}

theorem noKillExclusions (ex : ExitSpec K) (rows : List Signal) :
    KillExclusionsBacked ex rows [] := by
  intro s mem
  cases mem

theorem killExclusion_cons :
    KillExclusionsBacked exits approved (sig :: excluded) ↔
    (sig ∈ approved ∧ ∃ k, exits.externalKill k sig) ∧
      KillExclusionsBacked exits approved excluded := by
  constructor
  · exact fun h => ⟨h sig (.head _), fun s m => h s (.tail _ m)⟩
  · rintro ⟨head, tail⟩ s mem
    cases mem with
    | head => exact head
    | tail _ m => exact tail s m

theorem killExclusion_singleton {k : K} (possible : exits.externalKill k sig) :
    KillExclusionsBacked exits [sig] [sig] :=
  killExclusion_cons.mpr ⟨⟨.head _, k, possible⟩, noKillExclusions _ _⟩

theorem killExclusion_unbacked (ex : ExitSpec K) (mem : sig ∈ excluded)
    (missing : sig ∉ approved) : ¬ KillExclusionsBacked ex approved excluded :=
  fun h => missing (h sig mem).1

theorem killExclusion_impossible (rows : List Signal) (mem : sig ∈ excluded)
    (never : ∀ k, ¬ exits.externalKill k sig) : ¬ KillExclusionsBacked exits rows excluded := by
  intro h
  obtain ⟨k, possible⟩ := (h sig mem).2
  exact never k possible

end OSWitness.Deploy
end
