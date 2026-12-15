/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.LawsB3
/-!
# `Laws` for `linuxOS` (B6 integrator, D1654)

This file wires the laws proved in OS.lean and in the family law files into `Laws`. Each law still
owed is an explicit hypothesis (no `sorry`); the table below names its owner.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-! ## `Laws` (skeleton)

Each hypothesis is a law the families still owe for `linuxOS`. Its owner, as of D1654:

| law | owner |
|---|---|
| `CallsFramed`, `RegionsFramed`, `RowsKeepOutput` | B2 (the rows), with C1/B1 for the space rows |
| `SilentRseq`, `StepsKeepFootprints`, `ParkFrame` | B5 pipeline |
| `FootprintsDisjoint`, `SyncOfWords`, `SyncGhostFrame`, `FootprintsByCalls`, `FootprintCallsDetermined` | B5 sve-byte |

Discharged: `FaultsByRegion`, `StepsKeepOutput`, `ResidencyFrame` (B3, LawsB3.lean).
-/
theorem linuxOS_laws
    (callsFramed : (linuxOS vvar vdso fa).CallsFramed)
    (regionsFramed : (linuxOS vvar vdso fa).RegionsFramed)
    (silentRseq : (linuxOS vvar vdso fa).SilentRseq)
    (footprintsDisjoint : (linuxOS vvar vdso fa).FootprintsDisjoint)
    (parkFrame : (linuxOS vvar vdso fa).ParkFrame)
    (rowsKeepOutput : (linuxOS vvar vdso fa).RowsKeepOutput)
    (footprintsByCalls : (linuxOS vvar vdso fa).FootprintsByCalls)
    (syncOfWords : (linuxOS vvar vdso fa).SyncOfWords)
    (syncGhostFrame : (linuxOS vvar vdso fa).SyncGhostFrame)
    (stepsKeepFootprints : (linuxOS vvar vdso fa).StepsKeepFootprints)
    (footprintCallsDetermined : (linuxOS vvar vdso fa).FootprintCallsDetermined) :
    (linuxOS vvar vdso fa).Laws where
  callsFramed := callsFramed
  regionsFramed := regionsFramed
  faultsByRegion := linuxOS_faultsByRegion vvar vdso fa
  silentRseq := silentRseq
  resumeKeys := linuxOS_resumeKeys vvar vdso fa
  resumeShape := linuxOS_resumeShape vvar vdso fa
  launchShape := linuxOS_launchShape vvar vdso fa
  resumesNamed := linuxOS_resumesNamed vvar vdso fa
  footprintsDisjoint := footprintsDisjoint
  parkFrame := parkFrame
  launchOutputEmpty := linuxOS_launchOutputEmpty vvar vdso fa
  rowsKeepOutput := rowsKeepOutput
  stepsKeepOutput := linuxOS_stepsKeepOutput vvar vdso fa
  residencyFrame := linuxOS_residencyFrame vvar vdso fa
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
