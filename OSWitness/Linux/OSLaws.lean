/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.LawsB3
public import OSWitness.Linux.LawsB5
public import OSWitness.Linux.Calls.TableLawsLift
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
| `SilentRseq`, `StepsKeepFootprints`, `ParkFrame` | B5 pipeline |
| `FootprintsByCalls`, `FootprintCallsDetermined` | B5 sve-byte |

Discharged: `FaultsByRegion`, `StepsKeepOutput`, `ResidencyFrame` (B3, LawsB3.lean); `FootprintsDisjoint`,
`SyncOfWords`, `SyncGhostFrame` (B5, LawsB5.lean); `CallsFramed`, `RegionsFramed`, `RowsKeepOutput`
(B2, Calls/TableLawsLift.lean).
-/
theorem linuxOS_laws
    (silentRseq : (linuxOS vvar vdso fa).SilentRseq)
    (parkFrame : (linuxOS vvar vdso fa).ParkFrame)
    (footprintsByCalls : (linuxOS vvar vdso fa).FootprintsByCalls)
    (stepsKeepFootprints : (linuxOS vvar vdso fa).StepsKeepFootprints)
    (footprintCallsDetermined : (linuxOS vvar vdso fa).FootprintCallsDetermined) :
    (linuxOS vvar vdso fa).Laws where
  callsFramed := TableLaws.linuxOS_callsFramed vvar vdso fa
  regionsFramed := TableLaws.linuxOS_regionsFramed vvar vdso fa
  faultsByRegion := linuxOS_faultsByRegion vvar vdso fa
  silentRseq := silentRseq
  resumeKeys := linuxOS_resumeKeys vvar vdso fa
  resumeShape := linuxOS_resumeShape vvar vdso fa
  launchShape := linuxOS_launchShape vvar vdso fa
  resumesNamed := linuxOS_resumesNamed vvar vdso fa
  footprintsDisjoint := linuxOS_footprintsDisjoint vvar vdso fa
  parkFrame := parkFrame
  launchOutputEmpty := linuxOS_launchOutputEmpty vvar vdso fa
  rowsKeepOutput := TableLaws.linuxOS_rowsKeepOutput vvar vdso fa
  stepsKeepOutput := linuxOS_stepsKeepOutput vvar vdso fa
  residencyFrame := linuxOS_residencyFrame vvar vdso fa
  kernelRegionsVvar := linuxOS_kernelRegionsVvar vvar vdso fa
  footprintsByCalls := footprintsByCalls
  rowWritesDeclared := linuxOS_rowWritesDeclared vvar vdso fa
  rowReadsDeclared := linuxOS_rowReadsDeclared vvar vdso fa
  syncOfWords := linuxOS_syncOfWords vvar vdso fa
  syncGhostFrame := linuxOS_syncGhostFrame vvar vdso fa
  stepsKeepFootprints := stepsKeepFootprints
  footprintCallsDetermined := footprintCallsDetermined
  invLaunch := linuxOS_invLaunch vvar vdso fa
  invEvent := linuxOS_invEvent vvar vdso fa
  invGhost := linuxOS_invGhost vvar vdso fa
  invResidency := linuxOS_invResidency vvar vdso fa

end OSWitness.Linux
end
