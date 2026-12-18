/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.DeploymentProfile
public import OSWitness.Deploy.Premise

@[expose] public noncomputable section
namespace OSWitness.Deploy.V1
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

/-- DESIGN §7 `standard`: no tracer, no perf user access, and debug hardware, SPE and BRBE off. -/
def v1Observers : ObserverPolicy :=
  { tracer := false, perfUserAccess := false, debugHardware := false, spe := false, brbe := false }

/-- The complete processor set of the chip profile. -/
def v1Placement : PlacementPolicy := { cpus := IsaWitness.Chip.GB10.cpuIds, isolated := false }

/-- The stock gb10 memory policy, as measured:
- `transparent_hugepage/enabled` = `[madvise]`, recorded as `thp := true` (THP not `never`);
- `vm.overcommit_memory` = 0;
- swap on (`/swap.img`, 16G);
- `vm.nr_hugepages` = 0. -/
def v1Memory : MemoryPolicy := { thp := true, overcommit := 0, swap := true, hugepages := 0 }

/-- Single-process launch policy. The executable path and launch footprint are parameters.
The environment is empty and standard file descriptors are inherited. -/
def v1LaunchCfg (path : List UInt8) (footprint0 : State → List Buffer) : LaunchConfig :=
  { argv := [path], env := [], openFds := [0, 1, 2], rlimits := [(3, 8192 * 1024, 2 ^ 64 - 1)], inheritedMask := 0,
    inheritedIgnored := 0, files := [], footprint0 := footprint0, syncLocs0 := fun _ => [],
    dumpable0 := true, filters0 := [] }

/-- `GLIBC_TUNABLES=`, as the bytes an environment entry starts with. -/
def glibcTunablesPrefix : List UInt8 := "GLIBC_TUNABLES=".toUTF8.toList

/-- The launch personality of `standard` v1: PER_LINUX (0), the default (burn-3 dataPerms, DESIGN 7).
The launcher must not set it otherwise before the exec. `LaunchConfig` has no personality field, so
this is a pin the ledger cites. -/
def v1Personality : BitVec 32 := 0#32

/-- READ_IMPLIES_EXEC (`include/uapi/linux/personality.h:19`). -/
def readImpliesExec : BitVec 32 := 0x0400000#32

/-- v1 placement condition (reviewer-3 B7 M3; surge): every CPU of `v1Placement` implements FEAT_SSBS,
that is `ID_AA64PFR1_EL1.SSBS` (bits 7:4) is at least 1 as the kernel reads it at EL1. `pfr1El1 c` is that
register on CPU `c`. The kernel then has the system capability `ARM64_SSBS`, and `ssbs_thread_switch`
returns early (arch/arm64/kernel/process.c:547-563). Without it, a context switch rewrites PSTATE.SSBS
from the task's spectre-v4 mitigation state, which breaks "a switch resumes the saved registers" for SSBS.

Check the kernel capability separately. EL0 masks SSBS for CPUs affected by erratum 3194386
(cpufeature.c, lines 2418–2424). A masked read does not establish the EL1 value.
-/
def V1CpusHaveSsbs (pfr1El1 : Nat → BitVec 64) : Prop :=
  ∀ c ∈ v1Placement.cpus, (pfr1El1 c).extractLsb' 4 4 ≠ 0#4

variable (O : OSContract)

/-- The v1 standard deployment. Its external effects are exactly `EnvStep` (A-F2), and it excludes no
kills (each exclusion would need a ledger row, A-F9). -/
def v1Deploy (path : List UInt8) (footprint0 : State → List Buffer)
    (chip : OSWitness.Chip.ChipAssumptions) (agree : chip.AgreeOn v1Placement.cpus)
    (maintains : ∀ s k tid, O.resumeInv s k tid → v1Observers.Quiet s →
      (∃ c ∈ v1Placement.cpus, chip.onCore c s) → IsaWitness.Std.Cycle.ModelEmulatorOff s →
      IsaWitness.Std.Release.OsMaintainedPremises s)
    (Executes : RealRun → Prop) : DeploymentConstraints O :=
  { launchCfg := v1LaunchCfg path footprint0, observers := v1Observers, placement := v1Placement,
    memory := v1Memory, envEffects := EnvStep O, envNamed := fun _ _ _ _ _ h => h,
    excludedKills := [], chip := chip, agree := agree,
    maintains := maintains, Executes := Executes }

/-! ## Checks -/

end OSWitness.Deploy.V1
end
