/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
/-!
# The v1 standard deployment (DESIGN §7 `standard`, A-F12; lane B6, D1589). DRAFT.

The concrete policies are measured or declared, and each value cites where it comes from:
- signer launch inputs: D1578 REPORT, gb10 `~/fleet/sprint/single-thread-1578`;
- the CPU set and memory policy: read on gb10 (kernel 7.0.0-1019-nvidia) on 2026-12-15.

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

/-- The signer's launch (D1578):
- argv = [path], env = {}, stdin = /dev/null (fds 0, 1, 2 open), cwd = /;
- static PIE, so `ld.so` reads no files;
- no inherited blocked or ignored signals;
- no synchronization locations, since the program is single-threaded (A-F12).

- `rlimits`: the only limit the signer reads is `RLIMIT_STACK` (resource 3 on arm64): soft 8 MiB,
  hard `RLIM64_INFINITY` (`prlimit64(0, RLIMIT_STACK, NULL, {rlim_cur=8192*1024,
  rlim_max=RLIM64_INFINITY})`, `val/signer-single-1578.strace` line 7). Other limits are not recorded.

- `dumpable0 = true`, `filters0 = []` (D2129): the signer is not setuid/setgid and has no file
  capabilities, and is launched by its owner through `env -i`, so `begin_new_exec` sets
  `SUID_DUMP_USER`; no filter is installed before the exec. Measured at the first instruction (gdb
  `starti`, two runs): Seccomp 0, NoNewPrivs 0, CapEff 0, SigBlk 0, SigIgn 0, one thread
  (`inheritedMask = 0`, `inheritedIgnored = 0` are linked too, D2132; runtime-arch,
  rta-trustv/evidence-v1-launchstate-2026-12-17.md, addendum and addendum2: the mask and ignored values
  re-measured without gdb via /proc/self/status, 3 runs).

The main thread's footprint is B5's, so it is a parameter. -/
def v1LaunchCfg (path : List UInt8) (footprint0 : State → List Buffer) : LaunchConfig :=
  { argv := [path], env := [], openFds := [0, 1, 2], rlimits := [(3, 8192 * 1024, 2 ^ 64 - 1)], inheritedMask := 0,
    inheritedIgnored := 0, files := [], footprint0 := footprint0, syncLocs0 := fun _ => [],
    dumpable0 := true, filters0 := [] }

/-- The program `standard` v1 launches, pinned by its SHA-256 (D1662, Doug 2026-12-16): `signer-1657-p2.elf`,
the registered signer recipe (D1578) relinked with `-Wl,--wrap=initialize_libuv` and a no-op
`__wrap_initialize_libuv` (runtime-arch m13, `docs/ledger-research/measure/m13-libuv-probe.md`,
`m13/SHA256SUMS`; the baseline rebuild reproduces the previous pin `872a9eb9…3d3e` byte for byte).
- It is single-threaded by construction: libuv's event loop and its thread are never created. m13 (10
  runs, `strace -f`): 1 task, 0 clone/clone3, 0 epoll. The static call graph reaches no `lean_uv_*` and
  no Task creator.
- The seal (`PR_SET_NO_NEW_PRIVS`, `seccomp(SET_MODE_FILTER, TSYNC)`) and the output (the registered
  vector, sha256 `741ce57c…8abb8b`) are those of the previous pin. Its syscall sequence is the previous
  one minus the libuv block.
- Recipe: `specs/programs/v1-signer/07fea54d/source/` (`reproduce.sh`). It reproduces this sha byte for
  byte, including from a fresh clone (runtime-arch, main 2fe1864).
- Re-census, `docs/ledger-research/measure/m14-repin.md`: 10 `strace -f` runs with 1 task and 0 clone/fork,
  the registered output, and the seal (Threads 1, NoNewPrivs 1, Seccomp 2, 1 filter). 27 syscalls observed:
  `872a`'s minus clone3, epoll_*, eventfd2, pipe2, faccessat, getcpu and sched_yield.
  `docs/syscall-census.tsv` and `docs/signal-census.md` are regenerated for it.
- Not yet installed under `/usr/local/libexec/armcert/` (needs root; Doug). -/
def signerSha256 : String := "07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf"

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

Evidence on gb10 (kernel 7.0.0-1019-nvidia, 2026-12-15):
- the 20 CPUs are 10 Cortex-X925 (MIDR 410fd851) and 10 Cortex-A725 (MIDR 410fd871), read by MRS pinned
  to each CPU; both cores implement FEAT_SSBS (Arm TRMs);
- the register can NOT be read from EL0: both cores are on the erratum-3194386 list
  (cpu_errata.c `erratum_spec_ssbs_list`), so the kernel masks SSBS out of the EL0 view
  (cpufeature.c:2418-2424). The EL0 read gives `0x101`, SSBS = 0, on every CPU, and HWCAP `ssbs` is
  absent; neither shows the hardware value;
- runtime-arch's observation table: docs/ledger-research/phase-b/b7-observation.tsv;
- behaviour: docs/B7-ditprobe.out and docs/B7-ditprobe-repeat.out set SSBS = 0 at EL0 and read it back as 0 after a 20 ms nanosleep
  context switch. Without `ARM64_SSBS`, `spectre_v4_enable_task_mitigation` would have set it from the
  task's mitigation state (not requested under `prctl` mode, so SSBS = 1).

The launcher check is therefore the kernel's capability, not an EL0 read.
- EL1 evidence (Doug, root, 2026-12-15; docs/ledger-research/measure/ssbs-dmesg-doug-20261215.txt):
  every logged boot of gb10 (2025-07-02 twice, 2026-10-20 three times, in `/var/log/kern.log*`) has
  "CPU features: detected: Speculative Store Bypassing Safe (SSBS)", which is `ARM64_SSBS`, and "SSBS not
  fully self-synchronizing", which is the erratum-3194386 workaround.
- Caveat: the current boot (2026-10-25) has no captured line (`journalctl -k -b 0` is empty and dmesg has
  rotated). It is the same hardware, and the capability is detected from the raw ID registers.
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
