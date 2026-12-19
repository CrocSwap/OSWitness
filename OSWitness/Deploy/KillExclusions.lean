/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Family.Exits

@[expose] public section
namespace OSWitness.Deploy
open OSWitness.Contract
set_option autoImplicit false

/-- Each requested exclusion must name a possible external kill and have
a separate approval for that signal. The deployment ledger supplies the
approved list. This check cannot remove an event from the OS contract. -/
def KillExclusionsBacked {K : Type} (exits : ExitSpec K)
    (approved excluded : List Signal) : Prop :=
  ∀ sig ∈ excluded, sig ∈ approved ∧ ∃ k, exits.externalKill k sig

end OSWitness.Deploy
end
