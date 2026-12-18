/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
/-!
# The v1 standard deployment (DESIGN §7 `standard`, A-F12; lane B6, D1589). DRAFT.

The launch policy constrains a caller-supplied path and initial footprint.

What other lanes owe stays an explicit parameter of `v1Deploy`, never a `sorry`:
- the main thread's launch footprint (B5 launch; its grounding is `Premise.LaunchGround`, D2055);
- the chip and A-F5 agreement on the CPU set (Chip);
- R4 `maintains` (C0).

`Executes` is a parameter (E1, gate G-exec). `v1Deploy` passes it through and gives it no content.
-/
@[expose] public noncomputable section
namespace OSWitness.Deploy.V1
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

/-- DESIGN §7 `standard`: no tracer, no perf user access, and debug hardware, SPE and BRBE off. -/
def v1Observers : ObserverPolicy :=
  { tracer := false, perfUserAccess := false, debugHardware := false, spe := false, brbe := false }

/-- Every CPU of gb10: `/sys/devices/system/cpu/{possible,online}` = `0-19`. That is 10 X925 + 10 A725
cores, a heterogeneous set; A-F5 agreement on it is `agree`. Not isolated. -/
def v1Placement : PlacementPolicy := { cpus := List.range 20, isolated := false }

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

/-- The v1 launch sets no glibc tunable, so `glibc.mem.decorate_maps` keeps its default 0, and glibc
`__set_vma_name` never issues PR_SET_VMA (m10-setvma; DESIGN 7 prctl options; burn-3 PrctlOther). -/
theorem v1_no_glibc_tunables (path : List UInt8) (fp : State → List Buffer) :
    ∀ e ∈ (v1LaunchCfg path fp).env, ¬ glibcTunablesPrefix.IsPrefix e := by
  simp [v1LaunchCfg]

/-- The launch personality of `standard` v1: PER_LINUX (0), the default (burn-3 dataPerms, DESIGN 7).
The launcher must not set it otherwise before the exec. `LaunchConfig` has no personality field, so
this is a pin the ledger cites. -/
def v1Personality : BitVec 32 := 0#32

/-- READ_IMPLIES_EXEC (`include/uapi/linux/personality.h:19`). -/
def readImpliesExec : BitVec 32 := 0x0400000#32

/-- The v1 personality has no READ_IMPLIES_EXEC, so mmap and mprotect never add PROT_EXEC to a
PROT_READ request. -/
theorem v1Personality_no_rie : v1Personality &&& readImpliesExec = 0#32 := by decide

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

/-- `v1Deploy` gives `Executes` no content: it is exactly the parameter (E1). -/
theorem v1Deploy_executes (path : List UInt8) (fp : State → List Buffer) (chip) (agree) (mt)
    (E : RealRun → Prop) : (v1Deploy O path fp chip agree mt E).Executes = E := rfl

/-- The v1 observer policy forces single step off at every admitted resume. -/
theorem quiet_no_singlestep (s : State) (h : v1Observers.Quiet s) : s.regs.PSTATE.SS = 0#1 :=
  h.1 rfl

/-- The v1 observer policy forces debug off at every admitted resume. -/
theorem quiet_debug_off (s : State) (h : v1Observers.Quiet s) : IsaWitness.Std.Debug.Off s :=
  h.2.1 rfl rfl

/-- v1 declares no synchronization locations, so at launch no address is one. -/
theorem launch_no_syncLocs (path : List UInt8) (fp : State → List Buffer) (s : State) (va : VA) :
    ¬ InBuffers ((v1LaunchCfg path fp).syncLocs0 s) va := by
  simp [v1LaunchCfg, InBuffers]

/-- The v1 deployment admits no external effect outside `EnvStep`: nothing like a tracer write. -/
theorem env_named (path fp chip agree mt E) {k : O.K} {tid u k' u'}
    (h : (v1Deploy O path fp chip agree mt E).envEffects k tid u k' u') : EnvStep O k tid u k' u' := h

end OSWitness.Deploy.V1
end
