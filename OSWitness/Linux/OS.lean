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
public import OSWitness.Machine.CycleCfg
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

/-- The kernel-maintained system configuration at every EL0 resume (Doug D1702; DESIGN §7). These are
the `KernelMaintainedCfg`, `CatchQuiet` and `MemPremises.noAlignCheck` facts that Linux sets and keeps
whatever the observers are. The observer-dependent ones (MDSCR SS/MDE, SPE, BRBE, PMUSERENR) are the
deployment's `ObserverPolicy.Quiet`. Evidence per field is in `Ledger/premises.tsv`
(`OSWitness.Linux.LinuxCfg.*`) and `docs/phase-c/M0P-CFG-CLAUSES.md`:
- `extDebug`, `edscrNonDebug`: the first nine `kernelMaintainedCfgAtoms` (EDSCR.HDE/TDA, EDESR, EDECCR,
  OSECCR, EDECR.{RCE,OSUCE,SS,PME}) are zero and the PE is not in Debug state. The kernel has no
  writer for them (no-writer greps), OSECCR is never written and the OS lock is cleared at boot
  (`debug-monitors.c:132`), and no external debugger is attached to GB10 (Doug D1702 attestation);
- `mair`: the kernel loads the constant `MAIR_EL1_SET` (`arch/arm64/mm/proc.S:74`);
- `e0pd1`: `CONFIG_ARM64_E0PD=y`, `cpu_enable_e0pd` (`cpufeature.c:2256`), boot log "detected: E0PD";
- `noAlignCheck`: `INIT_SCTLR_EL1_MMU_ON` (`asm/sysreg.h:863`) has no `SCTLR_ELx_A`. -/
structure LinuxCfg (s : State) : Prop where
  extDebug : ∀ a ∈ IsaWitness.Std.Cycle.kernelMaintainedCfgAtoms.take 9, a.holds s.regs = true
  edscrNonDebug : (IsaWitness.Std.Atom.sys32 ._EDSCR 0 6 1#6).holds s.regs = true ∨
    (IsaWitness.Std.Atom.sys32 ._EDSCR 0 6 2#6).holds s.regs = true
  mair : IsaWitness.Std.MairEncodingsWellFormed s.regs
  e0pd1 : IsaWitness.Std.Cycle.EL0E0pd1 s.regs
  noAlignCheck : IsaWitness.Std.Translate.runVal (ArmFull.Functions.AlignmentEnforced ()) s = some false

/-- Data memory at every EL0 resume is backed RAM and the page tables are protected (Doug D1709):
IsaWitness `DataMemoryBacked`. Linux maps page-table pages only in the kernel's linear map, never at
EL0, and E0E = 0 (`INIT_SCTLR_EL1_MMU_ON`, `CONFIG_CPU_LITTLE_ENDIAN=y`); the v1 signer maps no
device memory. That every mapped RAM byte is in the model's memory is a model premise. Evidence per
field: the `linuxResumeInv` row of `Ledger/provided.tsv`. -/
def LinuxMemBacked (s : State) : Prop := IsaWitness.Std.Cycle.DataMemoryBacked s

/-- The Linux resume invariant (R1, D1654). When the kernel returns to a thread at EL0, it has
restored:
- EL0, AArch64, single-step clear (`ResumeBase`; arch/arm64/kernel/entry.S `kernel_exit 0`);
- present mappings inside the process's region set (`MapWithin`: the page tables are the VMAs');
- the thread's PAC keys (arch/arm64/include/asm/pointer_auth.h `ptrauth_keys_install_user`, on every
  return to user).
These are exactly what `ResumeShape` and `ResumeKeys` read. The rest of the system state the kernel
maintains (`KernelMaintainedCfg`, `CatchQuiet`, ...) is the deployment's (`Deploy.maintains`). -/
def linuxResumeInv (s : State) (k : LinuxK) (tid : Nat) : Prop :=
  ResumeBase s ∧ MapWithin (space.region k) s ∧ pacKeysOf s = linuxThreads.pacKeys k tid ∧ LinuxCfg s ∧
    LinuxMemBacked s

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
