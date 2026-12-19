/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Env

@[expose] public section
namespace OSWitness.Deploy
open OSWitness.Contract
set_option autoImplicit false

/-- The obligation on a candidate relation before packaging envNamed.
A deployment may admit a subset of the named effects. -/
def NamedEffects (O : OSContract)
    (effects : O.K → O.Tid → UserSide → O.K → UserSide → Prop) : Prop :=
  ∀ k tid u k' v, effects k tid u k' v → EnvStep O k tid u k' v

end OSWitness.Deploy
end
