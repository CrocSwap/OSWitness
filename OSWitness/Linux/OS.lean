/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Inv
public import OSWitness.Linux.AuxvLaunchFacts
public import OSWitness.Linux.Emulated
public import OSWitness.Linux.SigReturn
public import OSWitness.Linux.Threads
public import OSWitness.Linux.Exit
public import OSWitness.Linux.RseqRow
public import OSWitness.Linux.Calls.Table
public import OSWitness.Contract.Resume
/-!
# The Linux contract `linuxOS` (lane B6, integrator; boss 2026-12-15, D1654)

This file assembles the family instances, defines the Linux resume invariant, and proves the laws it
can. Each family belongs to its owner, and a change to a family goes to that owner.

| field | instance | file |
|---|---|---|
| `launch` | `linuxLaunch` | AuxvLaunch (B5) |
| `resumeInv` | `linuxResumeInv` | here (B6) |
| `inv` | `LinuxInv` | Inv (B6) |
| `space` | `space` | State |
| `calls` | `linuxCalls fa` | Calls/Table (B2) |
| `faults` | `gb10Faults linuxRseqOf` | Emulated, Faults (B3); `linuxRseqOf` RseqRow (B5) |
| `signals` | `linuxSignals vdso` | SigReturn (B4) |
| `provided` | `provided vvar` | Vdso (B3) |
| `threads` | `linuxThreads` | Threads (B5) |
| `exits` | `linuxExits` | Exit (B5) |

`vvar` and `vdso` are the exec-chosen bases (AT_SYSINFO_EHDR for `vdso`). `fa` is the action of a
non-empty seccomp filter list (Calls/Table: uninterpreted until the v1 filter is decoded).

`linuxOS_laws` proves `Laws` from the laws still owed by the families, each an explicit hypothesis
(no `sorry`). The table below lists the owner of each.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The Linux resume invariant (R1, D1654). When the kernel returns to a thread at EL0, it has
restored:
- EL0, AArch64, single-step clear (`ResumeBase`; arch/arm64/kernel/entry.S `kernel_exit 0`);
- present mappings inside the process's region set (`MapWithin`: the page tables are the VMAs');
- the thread's PAC keys (arch/arm64/include/asm/pointer_auth.h `ptrauth_keys_install_user`, on every
  return to user).
These are exactly what `ResumeShape` and `ResumeKeys` read. The rest of the system state the kernel
maintains (`KernelMaintainedCfg`, `CatchQuiet`, ...) is the deployment's (`Deploy.maintains`). -/
def linuxResumeInv (s : State) (k : LinuxK) (tid : Nat) : Prop :=
  ResumeBase s ∧ MapWithin (space.region k) s ∧ pacKeysOf s = linuxThreads.pacKeys k tid

/-- The Linux contract on GB10, for a process whose vvar and vDSO are at `vvar` and `vdso`. -/
def linuxOS (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) : OSContract where
  K := LinuxK
  Tid := Nat
  launch := linuxLaunch
  resumeInv := linuxResumeInv
  inv := LinuxInv
  space := space
  calls := linuxCalls fa
  faults := gb10Faults linuxRseqOf
  signals := linuxSignals vdso
  provided := provided vvar
  threads := linuxThreads
  exits := linuxExits

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-! ## The invariant laws (D1602)

`LinuxInv` has no fields yet (Inv.lean), so all four laws hold at once. They are stated here so that
each field added later must be proved preserved. -/

theorem linuxOS_invLaunch : (linuxOS vvar vdso fa).InvLaunch :=
  fun _ _ _ _ => ⟨⟩

theorem linuxOS_invEvent : (linuxOS vvar vdso fa).InvEvent :=
  fun _ _ _ _ _ _ _ _ _ => ⟨⟩

theorem linuxOS_invGhost : (linuxOS vvar vdso fa).InvGhost :=
  fun _ _ _ _ _ => ⟨⟩

theorem linuxOS_invResidency : (linuxOS vvar vdso fa).InvResidency :=
  fun _ _ _ _ => ⟨⟩

/-! ## The resume laws (R1, D1654) -/

theorem linuxOS_resumeShape : (linuxOS vvar vdso fa).ResumeShape :=
  fun _ _ _ h => ⟨h.1, h.2.1⟩

theorem linuxOS_resumeKeys : (linuxOS vvar vdso fa).ResumeKeys :=
  fun _ _ _ h => h.2.2

theorem linuxOS_resumesNamed : (linuxOS vvar vdso fa).ResumesNamed :=
  OSContract.resumesNamed_holds _

/-! ## Laws from the families -/

/-- E-2 (A-F2a): `KernelRegionsVvar` holds for `linuxOS`, at every kernel state (no invariant
needed): the Linux `provided.kernelRegions k` is the read-only vvar-backed bytes of `k` (sve-c,
main 2695f86). This closes burn-3's F-B3-1 B6 dependency. -/
theorem linuxOS_kernelRegionsVvar : (linuxOS vvar vdso fa).KernelRegionsVvar :=
  kernelRegionsVvar (vvar := vvar) rfl HEq.rfl HEq.rfl

theorem linuxOS_launchShape : (linuxOS vvar vdso fa).LaunchShape :=
  linuxLaunch_shape

theorem linuxOS_launchOutputEmpty : (linuxOS vvar vdso fa).LaunchOutputEmpty :=
  linuxLaunch_outputEmpty

theorem linuxOS_rowWritesDeclared : (linuxOS vvar vdso fa).RowWritesDeclared :=
  linuxCalls_writesDeclared fa

theorem linuxOS_rowReadsDeclared : (linuxOS vvar vdso fa).RowReadsDeclared :=
  linuxCalls_readsDeclared fa

/-! ## `Laws` (skeleton)

Each hypothesis is a law the families still owe for `linuxOS`. Its owner, as of D1654:

| law | owner |
|---|---|
| `CallsFramed`, `RegionsFramed`, `RowsKeepOutput` | B2 (the rows), with C1/B1 for the space rows |
| `FaultsByRegion`, `StepsKeepOutput`, `ResidencyFrame` | B3 (faults, space) |
| `SilentRseq`, `FootprintsDisjoint`, `ParkFrame`, `FootprintsByCalls`, `SyncOfWords`, `SyncGhostFrame`, `StepsKeepFootprints`, `FootprintCallsDetermined` | B5 (threads, rseq, futex) |
-/
theorem linuxOS_laws
    (callsFramed : (linuxOS vvar vdso fa).CallsFramed)
    (regionsFramed : (linuxOS vvar vdso fa).RegionsFramed)
    (faultsByRegion : (linuxOS vvar vdso fa).FaultsByRegion)
    (silentRseq : (linuxOS vvar vdso fa).SilentRseq)
    (footprintsDisjoint : (linuxOS vvar vdso fa).FootprintsDisjoint)
    (parkFrame : (linuxOS vvar vdso fa).ParkFrame)
    (rowsKeepOutput : (linuxOS vvar vdso fa).RowsKeepOutput)
    (stepsKeepOutput : (linuxOS vvar vdso fa).StepsKeepOutput)
    (residencyFrame : (linuxOS vvar vdso fa).ResidencyFrame)
    (footprintsByCalls : (linuxOS vvar vdso fa).FootprintsByCalls)
    (syncOfWords : (linuxOS vvar vdso fa).SyncOfWords)
    (syncGhostFrame : (linuxOS vvar vdso fa).SyncGhostFrame)
    (stepsKeepFootprints : (linuxOS vvar vdso fa).StepsKeepFootprints)
    (footprintCallsDetermined : (linuxOS vvar vdso fa).FootprintCallsDetermined) :
    (linuxOS vvar vdso fa).Laws where
  callsFramed := callsFramed
  regionsFramed := regionsFramed
  faultsByRegion := faultsByRegion
  silentRseq := silentRseq
  resumeKeys := linuxOS_resumeKeys vvar vdso fa
  resumeShape := linuxOS_resumeShape vvar vdso fa
  launchShape := linuxOS_launchShape vvar vdso fa
  resumesNamed := linuxOS_resumesNamed vvar vdso fa
  footprintsDisjoint := footprintsDisjoint
  parkFrame := parkFrame
  launchOutputEmpty := linuxOS_launchOutputEmpty vvar vdso fa
  rowsKeepOutput := rowsKeepOutput
  stepsKeepOutput := stepsKeepOutput
  residencyFrame := residencyFrame
  kernelRegionsVvar := linuxOS_kernelRegionsVvar vvar vdso fa
  footprintsByCalls := footprintsByCalls
  rowWritesDeclared := linuxOS_rowWritesDeclared vvar vdso fa
  rowReadsDeclared := linuxOS_rowReadsDeclared vvar vdso fa
  syncOfWords := syncOfWords
  syncGhostFrame := syncGhostFrame
  stepsKeepFootprints := stepsKeepFootprints
  footprintCallsDetermined := footprintCallsDetermined
  invLaunch := linuxOS_invLaunch vvar vdso fa
  invEvent := linuxOS_invEvent vvar vdso fa
  invGhost := linuxOS_invGhost vvar vdso fa
  invResidency := linuxOS_invResidency vvar vdso fa

end OSWitness.Linux
end
