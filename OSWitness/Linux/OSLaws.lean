/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.LawsB3
public import OSWitness.Linux.LawsB5
public import OSWitness.Linux.Calls.TableLawsLift
public import OSWitness.Linux.InvLaws
/-!
# `Laws` for `linuxOS` (B6 integrator, D1654)

This file wires the laws proved in OS.lean and in the family law files into `Laws`.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-! ## `Laws`

Every law holds for `linuxOS`, unconditionally (D1654; reviewer-3 MED-1 closed):
- B6, OS.lean: resume laws, launch, rows read/written, `KernelRegionsVvar`, `Inv*`;
- B3, LawsB3.lean: `FaultsByRegion`, `StepsKeepOutput`, `ResidencyFrame` (sve-c);
- B2, Calls/TableLawsLift.lean: `CallsFramed`, `RegionsFramed`, `RowsKeepOutput` (surge);
- B5, LawsB5.lean: `FootprintsDisjoint`, `SyncOfWords`, `SyncGhostFrame`, `FootprintsByCalls`,
  `FootprintCallsDetermined`, `SilentRseq`, `ParkFrame`, `StepsKeepFootprints` (sve-byte).
-/
theorem linuxOS_laws : (linuxOS vvar vdso fa).Laws where
  callsFramed := TableLaws.linuxOS_callsFramed vvar vdso fa
  regionsFramed := TableLaws.linuxOS_regionsFramed vvar vdso fa
  faultsByRegion := linuxOS_faultsByRegion vvar vdso fa
  silentRseq := linuxOS_silentRseq vvar vdso fa
  resumeKeys := linuxOS_resumeKeys vvar vdso fa
  resumeShape := linuxOS_resumeShape vvar vdso fa
  launchShape := linuxOS_launchShape vvar vdso fa
  resumesNamed := linuxOS_resumesNamed vvar vdso fa
  footprintsDisjoint := linuxOS_footprintsDisjoint vvar vdso fa
  parkFrame := linuxOS_parkFrame vvar vdso fa
  launchOutputEmpty := linuxOS_launchOutputEmpty vvar vdso fa
  rowsKeepOutput := TableLaws.linuxOS_rowsKeepOutput vvar vdso fa
  stepsKeepOutput := linuxOS_stepsKeepOutput vvar vdso fa
  residencyFrame := linuxOS_residencyFrame vvar vdso fa
  kernelRegionsVvar := linuxOS_kernelRegionsVvar vvar vdso fa
  footprintsByCalls := linuxOS_footprintsByCalls vvar vdso fa
  rowWritesDeclared := linuxOS_rowWritesDeclared vvar vdso fa
  rowReadsDeclared := linuxOS_rowReadsDeclared vvar vdso fa
  syncOfWords := linuxOS_syncOfWords vvar vdso fa
  syncGhostFrame := linuxOS_syncGhostFrame vvar vdso fa
  stepsKeepFootprints := linuxOS_stepsKeepFootprints vvar vdso fa
  footprintCallsDetermined := linuxOS_footprintCallsDetermined vvar vdso fa
  invLaunch := linuxOS_invLaunch vvar vdso fa
  invEvent := linuxOS_invEvent vvar vdso fa
  invGhost := linuxOS_invGhost vvar vdso fa
  invResidency := linuxOS_invResidency vvar vdso fa
  arrivalsFramed := linuxOS_arrivalsFramed vvar vdso fa

end OSWitness.Linux
end
