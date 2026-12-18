/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Effects
public import OSWitness.Linux.Restart
public import OSWitness.Linux.AuxvLaunchFacts
public import OSWitness.Linux.Calls.Table
public import OSWitness.Linux.VdsoFacts
public import OSWitness.Linux.Faults
public import OSWitness.Contract.Resume
public import OSWitness.Linux.OSDefs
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

`linuxOS_laws` (OSLaws.lean) assembles `Laws` from these and the family law files.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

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
  fun _ _ _ h => h.2.2.1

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

end OSWitness.Linux
end
