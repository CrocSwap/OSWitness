/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Env
public import IsaWitness.Cycle.Interface.L6Premises
/-!
# Deployment constraints (DESIGN §7). Definitions only; `standard` is one instance (later).
-/
@[expose] public noncomputable section
namespace OSWitness.Deploy
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

structure LaunchConfig where
  argv : List (List UInt8)
  env : List (List UInt8)
  openFds : List Nat
  rlimits : List (Nat × Nat × Nat)
  inheritedMask : BitVec 64
  inheritedIgnored : BitVec 64
  /-- Files `ld.so` may read and map (paths). -/
  files : List (List UInt8)

structure ObserverPolicy where
  tracer : Bool
  perfUserAccess : Bool
  debugHardware : Bool
  spe : Bool
  brbe : Bool

structure PlacementPolicy where
  /-- CPU numbers the process may run on; may span core types. -/
  cpus : List Nat
  isolated : Bool

structure MemoryPolicy where
  thp : Bool
  overcommit : Nat
  swap : Bool
  hugepages : Nat

structure DeploymentConstraints (O : OSContract) where
  launchCfg : LaunchConfig
  observers : ObserverPolicy
  placement : PlacementPolicy
  memory : MemoryPolicy
  /-- External effects the deployment admits while EL0 runs; each is one of the named effects
  (A-F2). The standard deployment admits exactly `EnvStep`. -/
  envEffects : O.K → O.Tid → UserSide → O.K → UserSide → Prop
  envNamed : ∀ k tid u k' u', envEffects k tid u k' u' → EnvStep O k tid u k' u'
  /-- External kills the deployment excludes; each exclusion needs a ledger row (A-F9). -/
  excludedKills : List Signal
  /-- The machine-state constraints the deployment imposes at a resume. -/
  admits : State → Prop
  maintains : ∀ s k tid, O.resumeInv s k tid → admits s →
    IsaWitness.Std.Release.OsMaintainedPremises s

end OSWitness.Deploy
end
