/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Residency
public import OSWitness.Deploy.Env
public import OSWitness.Deploy.Maintained
public import OSWitness.Chip.Interface
public import OSWitness.Machine.MultiCore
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
  /-- A-F7 declared data, read off the launch state: the main thread's footprint (its stack below
  the launch SP, its TLS) and the synchronization locations. -/
  footprint0 : State → List Buffer
  syncLocs0 : State → List Buffer
  /-- D2129: the dumpable state at exec (`SUID_DUMP_USER` = `true`), a deployment fact, not an exec
  law (fs/exec.c:1210-1215 depends on the executable's readability and the ids). Linked to the
  launch kernel record by `Standard.LaunchCfgK`. -/
  dumpable0 : Bool
  /-- D2129: the seccomp filter programs inherited across exec (they survive it), newest first. -/
  filters0 : List (List Nat)

structure ObserverPolicy where
  tracer : Bool
  perfUserAccess : Bool
  debugHardware : Bool
  spe : Bool
  brbe : Bool

/-- With no debug hardware attached, the nine external-debug controls (the first nine IsaWitness
`kernelMaintainedCfgAtoms`: EDSCR.HDE/TDA, EDESR, EDECCR, OSECCR_EL1[31:0], EDECR.{OSUCE,RCE,SS,PME})
read 0. A deployment premise (Doug D1728; phasec premises.tsv D-EXTDEBUG): no external debugger since
cold reset (D1702 attestation); their reset values are UNKNOWN/IMPDEF, assumed 0 on GB10, unverified. -/
def ExtDebugQuiet (s : State) : Prop :=
  ∀ a ∈ IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms.take 9, a.holds s.regs = true

/-- R4: the machine-state constraints an observer policy imposes at a resume. With no tracer, no
single step; with no tracer and no debug hardware, debug is off; with no user perf access, the PMU
user enables are off. With SPE off, the profiling buffer and sampling are disabled and no sample is in
flight; with BRBE off, branch recording is disabled. These are the SPE and BRBE atoms of IsaWitness
`kernelMaintainedCfgAtoms` (D1702, R-1 (ii)). With no debug hardware, the external-debug controls
are clear: the first nine `kernelMaintainedCfgAtoms` (EDSCR.HDE/TDA, EDESR, EDECCR, OSECCR_EL1[31:0],
EDECR.{OSUCE,RCE,SS,PME}) read 0 (Doug D1728). Evidence: no external debugger has been attached since
cold reset (Doug D1702 attestation) and Linux writes none of them; their architectural reset values
are UNKNOWN/IMPDEF and are assumed 0 on GB10, unverified (a deployment premise). -/
def ObserverPolicy.Quiet (p : ObserverPolicy) (s : State) : Prop :=
  (p.tracer = false → s.regs.PSTATE.SS = 0#1) ∧
  (p.tracer = false → p.debugHardware = false → IsaWitness.Std.Debug.Off s) ∧
  (p.perfUserAccess = false → IsaWitness.Std.PerfUserAccessOff s) ∧
  (p.spe = false → ∀ a ∈ ([.sys64 .PMBLIMITR_EL1 0 1 0#1, .sys64 .PMSCR_EL1 0 1 0#1,
      .sys64 .PMSCR_EL2 0 1 0#1, .sysBool .SPESampleInFlight false] : IsaWitness.Std.Ctx),
      a.holds s.regs = true) ∧
  (p.brbe = false → ∀ a ∈ ([.sys64 .BRBCR_EL1 0 1 0#1, .sys64 .BRBCR_EL2 0 1 0#1] :
      IsaWitness.Std.Ctx), a.holds s.regs = true) ∧
  (p.debugHardware = false → ExtDebugQuiet s)

structure PlacementPolicy where
  /-- CPU numbers the process may run on; may span core types. -/
  cpus : List Nat
  isolated : Bool

structure MemoryPolicy where
  thp : Bool
  overcommit : Nat
  swap : Bool
  hugepages : Nat
  /-- No endpoint evidence is inferred for existing deployment instances. -/
  residency : ResidencyPolicy := .unspecified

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
  /-- The chip, and A-F5: every core of the CPU set agrees on the EL0 view. -/
  chip : OSWitness.Chip.ChipAssumptions
  agree : chip.AgreeOn placement.cpus
  /-- R4: the cycle-start premises hold at every resume, from C0, the observer policy (the
  admitted states are `observers.Quiet`, not a free predicate), the chip (the resuming core is one
  of the placement's cores) and the model's emulator-termination switch being off (Doug D1707). -/
  maintains : ∀ s k tid, O.resumeInv s k tid → observers.Quiet s →
    (∃ c ∈ placement.cpus, chip.onCore c s) → IsaWitness.Std.Cycle.ModelEmulatorOff s →
    IsaWitness.Std.Release.OsMaintainedPremises s
  /-- Doug D1583: `x` is an execution of this deployment. A parameter: no definition and no axiom.
  Its intended meaning is that the image bytes at exec time equal the deployment's pinned image,
  the deployment's constraints hold in `x` (including `Deploy.SingleThread`), and the chip conforms
  to the chip interface (`chip`). The trusted premise (`Deploy.Trust`) speaks only about runs
  with `Executes x`. -/
  Executes : RealRun → Prop

end OSWitness.Deploy
end
