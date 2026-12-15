/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Inv
public import OSWitness.Linux.AuxvLaunch
public import OSWitness.Linux.Emulated
public import OSWitness.Linux.SigReturn
public import OSWitness.Linux.Threads
public import OSWitness.Linux.Exit
public import OSWitness.Linux.RseqRow
/-!
# The Linux contract `linuxOS` (lane B6, integrator; boss 2026-12-15)

This file only imports and assembles the family instances. Each family is its owner's; a change goes
to that owner.

| field | instance | file |
|---|---|---|
| `launch` | `linuxLaunch` | AuxvLaunch (B5) |
| `inv` | `LinuxInv` | Inv (B6) |
| `space` | `space` | State |
| `faults` | `gb10Faults linuxRseqOf` | Emulated, Faults (B3); `linuxRseqOf` RseqRow (B5) |
| `signals` | `linuxSignals vdso` | SigReturn (B4) |
| `provided` | `provided vvar` | Vdso (B3) |
| `threads` | `linuxThreads` | Threads (B5) |
| `exits` | `linuxExits` | Exit (B5) |

Still parameters, because no instance exists yet:
- `calls : CallTable LinuxK Nat`. The rows exist (Linux/Calls, B2), but the number→row map, the
  seccomp decision over `k.seccompFilters`, and the declared `readsOf`/`writesOf`/`syncOf` do not
  (asked of B2);
- `resumeInv`. No Linux definition yet (asked of boss for an owner).

`vvar` and `vdso` are the exec-chosen bases (AT_SYSINFO_EHDR for `vdso`).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The Linux contract on GB10, for a process whose vvar and vDSO are at `vvar` and `vdso`. -/
def linuxOS (vvar vdso : VA) (calls : CallTable LinuxK Nat)
    (resumeInv : State → LinuxK → Nat → Prop) : OSContract where
  K := LinuxK
  Tid := Nat
  launch := linuxLaunch
  resumeInv := resumeInv
  inv := LinuxInv
  space := space
  calls := calls
  faults := gb10Faults linuxRseqOf
  signals := linuxSignals vdso
  provided := provided vvar
  threads := linuxThreads
  exits := linuxExits

variable (vvar vdso : VA) (calls : CallTable LinuxK Nat) (resumeInv : State → LinuxK → Nat → Prop)

/-! ## The invariant laws (D1602)

`LinuxInv` has no fields yet (Inv.lean), so all four laws hold at once. They are stated here so that
each field added later must be proved preserved. -/

theorem linuxOS_invLaunch : (linuxOS vvar vdso calls resumeInv).InvLaunch :=
  fun _ _ _ _ => ⟨⟩

theorem linuxOS_invEvent : (linuxOS vvar vdso calls resumeInv).InvEvent :=
  fun _ _ _ _ _ _ _ _ _ => ⟨⟩

theorem linuxOS_invGhost : (linuxOS vvar vdso calls resumeInv).InvGhost :=
  fun _ _ _ _ _ => ⟨⟩

theorem linuxOS_invResidency : (linuxOS vvar vdso calls resumeInv).InvResidency :=
  fun _ _ _ _ => ⟨⟩

/-- E-2 (A-F2a): `KernelRegionsVvar` holds for `linuxOS`, at every kernel state (no invariant
needed): the Linux `provided.kernelRegions k` is the read-only vvar-backed bytes of `k` (sve-c,
main 2695f86). This closes burn-3's F-B3-1 B6 dependency. -/
theorem linuxOS_kernelRegionsVvar : (linuxOS vvar vdso calls resumeInv).KernelRegionsVvar :=
  kernelRegionsVvar (vvar := vvar) rfl HEq.rfl HEq.rfl

end OSWitness.Linux
end
