/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Laws

@[expose] public section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract}

/-- The outcome keeps the output of `k`. -/
def OSContract.KeepsOutput (O : OSContract) (k : O.K) (o : EventOutcome O.K O.Tid) : Prop :=
  ∀ k', o.kOf = some k' → O.Output k' = O.Output k

end OSWitness.Contract
end
