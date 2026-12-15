/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
/-!
# The v1 standard deployment (DESIGN §7 `standard`, A-F12; lane B6, D1589). DRAFT.

The concrete policies are measured or declared, and each value cites where it comes from:
- signer launch inputs: D1578 REPORT, gb10 `~/fleet/sprint/single-thread-1578`;
- the CPU set and memory policy: read on gb10 (kernel 7.0.0-1019-nvidia) on 2026-12-15.

What other lanes owe stays an explicit parameter of `v1Deploy`, never a `sorry`:
- the main thread's launch footprint and its grounding `launchFootprints` (B5 launch);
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
def observers : ObserverPolicy :=
  { tracer := false, perfUserAccess := false, debugHardware := false, spe := false, brbe := false }

/-- Every CPU of gb10: `/sys/devices/system/cpu/{possible,online}` = `0-19`. That is 10 X925 + 10 A725
cores, a heterogeneous set; A-F5 agreement on it is `agree`. Not isolated. -/
def placement : PlacementPolicy := { cpus := List.range 20, isolated := false }

/-- The stock gb10 memory policy, as measured:
- `transparent_hugepage/enabled` = `[madvise]`, recorded as `thp := true` (THP not `never`);
- `vm.overcommit_memory` = 0;
- swap on (`/swap.img`, 16G);
- `vm.nr_hugepages` = 0. -/
def memory : MemoryPolicy := { thp := true, overcommit := 0, swap := true, hugepages := 0 }

/-- The signer's launch (D1578):
- argv = [path], env = {}, stdin = /dev/null (fds 0, 1, 2 open), cwd = /;
- static PIE, so `ld.so` reads no files;
- no inherited blocked or ignored signals;
- no synchronization locations, since the program is single-threaded (A-F12).

The main thread's footprint is B5's, so it is a parameter. TODO(B6): `rlimits` (not yet measured). -/
def launchCfg (path : List UInt8) (footprint0 : State → List Buffer) : LaunchConfig :=
  { argv := [path], env := [], openFds := [0, 1, 2], rlimits := [], inheritedMask := 0,
    inheritedIgnored := 0, files := [], footprint0 := footprint0, syncLocs0 := fun _ => [] }

variable (O : OSContract)

/-- The v1 standard deployment. Its external effects are exactly `EnvStep` (A-F2), and it excludes no
kills (each exclusion would need a ledger row, A-F9). -/
def v1Deploy (path : List UInt8) (footprint0 : State → List Buffer)
    (launchFootprints : ∀ s k tid, O.launch.init s k tid →
      (∀ va, O.threads.footprint k tid va ↔ InBuffers ((launchCfg path footprint0).footprint0 s) va) ∧
      (∀ tid' va, tid' ≠ tid → ¬ O.threads.footprint k tid' va) ∧
      (∀ va, O.threads.syncLocs k va ↔ InBuffers ((launchCfg path footprint0).syncLocs0 s) va))
    (chip : OSWitness.Chip.ChipAssumptions) (agree : chip.AgreeOn placement.cpus)
    (maintains : ∀ s k tid, O.resumeInv s k tid → observers.Quiet s →
      IsaWitness.Std.Release.OsMaintainedPremises s)
    (Executes : RealRun → Prop) : DeploymentConstraints O :=
  { launchCfg := launchCfg path footprint0, observers := observers, placement := placement,
    memory := memory, envEffects := EnvStep O, envNamed := fun _ _ _ _ _ h => h,
    launchFootprints := launchFootprints, excludedKills := [], chip := chip, agree := agree,
    maintains := maintains, Executes := Executes }

/-! ## Checks -/

/-- `v1Deploy` gives `Executes` no content: it is exactly the parameter (E1). -/
theorem v1Deploy_executes (path : List UInt8) (fp : State → List Buffer) (lf) (chip) (agree) (mt)
    (E : RealRun → Prop) : (v1Deploy O path fp lf chip agree mt E).Executes = E := rfl

/-- The v1 observer policy forces single step off at every admitted resume. -/
theorem quiet_no_singlestep (s : State) (h : observers.Quiet s) : s.regs.PSTATE.SS = 0#1 :=
  h.1 rfl

/-- The v1 observer policy forces debug off at every admitted resume. -/
theorem quiet_debug_off (s : State) (h : observers.Quiet s) : IsaWitness.Std.Debug.Off s :=
  h.2.1 rfl rfl

/-- v1 declares no synchronization locations, so at launch no address is one. -/
theorem launch_no_syncLocs (path : List UInt8) (fp : State → List Buffer) (s : State) (va : VA) :
    ¬ InBuffers ((launchCfg path fp).syncLocs0 s) va := by
  simp [launchCfg, InBuffers]

/-- The v1 deployment admits no external effect outside `EnvStep`: nothing like a tracer write. -/
theorem env_named (path fp lf chip agree mt E) {k : O.K} {tid u k' u'}
    (h : (v1Deploy O path fp lf chip agree mt E).envEffects k tid u k' u') : EnvStep O k tid u k' u' := h

end OSWitness.Deploy.V1
end
