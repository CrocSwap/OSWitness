/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.HostInterval

@[expose] public section
namespace OSWitness.Deploy.HostReadout
set_option autoImplicit false

/-- HOST-READOUT-PRIV. The caller supplies every available OS and driver
read capability, including unused ones, with accurate principal and channel
classification. Activity statistics and self-timing have separate policies. -/
inductive Principal where
  | root | supervisor | other (id : Nat)
  deriving DecidableEq

inductive Channel where
  | clockOrThrottle | thermalOrFan | electrical
  | staticLimit | activity | selfTiming
  deriving DecidableEq

structure Capability where
  reader : Principal
  channel : Channel
  variesWithRun : Bool

def Safe (c : Capability) : Prop :=
  c.variesWithRun = true →
  c.channel ∈ [Channel.clockOrThrottle, .thermalOrFan, .electrical] →
  c.reader = .root ∨ c.reader = .supervisor

def Holds (h : HostInterval (List Capability)) : Prop :=
  h.Throughout fun capabilities => ∀ c ∈ capabilities, Safe c

end OSWitness.Deploy.HostReadout
end
