/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.EffectSelection
public import OSWitness.Deploy.V1EnvEffects

public section
namespace OSWitness.Deploy.V1
open OSWitness.Contract
set_option autoImplicit false

/-- For any matched v1 instance the complete named relation is selected
and no signal exclusion is requested. The run filter remains a parameter. -/
theorem v1EffectSelection (O : OSContract) (path fp chip agree mt runs)
    (p : PlatformSelection) (matchPlatform : p.Matches (v1Deploy O path fp chip agree mt runs)) :
    EffectSelection (v1Deploy O path fp chip agree mt runs) p (EnvStep O) [] :=
  ⟨matchPlatform, v1Deploy_envEffects O path fp chip agree mt runs, noKillExclusions O.exits []⟩

end OSWitness.Deploy.V1
end
