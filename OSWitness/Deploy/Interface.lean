/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Spec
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
  /-- External effects allowed on the user side (none in `standard`). -/
  envEffects : State → State → Prop
  /-- The machine-state constraints the deployment imposes at a resume. -/
  admits : State → Prop
  maintains : ∀ s k tid, O.resumeInv s k tid → admits s →
    IsaWitness.Std.Release.OsMaintainedPremises s

end OSWitness.Deploy
end
