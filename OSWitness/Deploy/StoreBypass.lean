/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval

@[expose] public section
namespace OSWitness.Deploy.StoreBypass
set_option autoImplicit false

/-- SSB-MITIGATED. Each observation covers the actual speculative loads
of one deployment thread step, including squashed ones. The supplied list
records older stores bypassed by the load, using resolved physical byte identities.
Normalize aliases including top-byte tags and enumerate each byte of
partial overlaps before supplying observations. Kernel route coverage
starts at launch. Actual translations and route enforcement are external. -/
structure LoadByte where
  address : Nat
  bypassedOlderStoreBytes : List Nat

structure Step where
  tid : Nat
  loads : List LoadByte
  writesSSBS : Bool

structure Observation where
  steps : List Step
  executableSSBSWrites : List Nat

/-- From seal (or earlier under the kernel route), supply every thread step
and every EL0-executable SSBS write location, including vDSO code. External
behavioral obligation. Kernel flags alone cannot establish this history. -/
def Safe (s : Observation) : Prop :=
  s.executableSSBSWrites = [] ∧
  ∀ t ∈ s.steps, t.writesSSBS = false ∧
    ∀ l ∈ t.loads, l.address ∉ l.bypassedOlderStoreBytes

def Holds (h : HostInterval Observation) : Prop := h.Throughout Safe

end OSWitness.Deploy.StoreBypass
end
