/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Inv
public import OSWitness.Linux.AuxvLaunch
public import OSWitness.Linux.Emulated
public import OSWitness.Linux.SigReturn
public import OSWitness.Linux.Threads
public import OSWitness.Linux.Exit
public import OSWitness.Linux.RseqRow
public import OSWitness.Linux.Calls.TableDefs
public import OSWitness.Linux.Vdso
public import OSWitness.Machine.ResumeContext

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
- `edscrNonDebug`: the PE is not in Debug state (EDSCR.STATUS Non-debug or restarting). The first nine
  `kernelMaintainedCfgAtoms` (external-debug controls) are not Linuxs: they are the deployments
  observer policy (`ObserverPolicy.Quiet`, `debugHardware = false`; Doug D1728);
- `mair`: the kernel loads the constant `MAIR_EL1_SET` (`arch/arm64/mm/proc.S:74`);
- `e0pd1`: `CONFIG_ARM64_E0PD=y`, `cpu_enable_e0pd` (`cpufeature.c:2256`), boot log "detected: E0PD";
- `noAlignCheck`: `INIT_SCTLR_EL1_MMU_ON` (`asm/sysreg.h:863`) has no `SCTLR_ELx_A`. -/
structure LinuxCfg (s : State) : Prop where
  edscrNonDebug : (IsaWitness.Std.Atom.sys32 ._EDSCR 0 6 1#6).holds s.regs = true ∨
    (IsaWitness.Std.Atom.sys32 ._EDSCR 0 6 2#6).holds s.regs = true
  mair : IsaWitness.Std.MairEncodingsWellFormed s.regs
  e0pd1 : IsaWitness.Std.Cycle.EL0E0pd1 s.regs
  noAlignCheck : IsaWitness.Std.Translate.runVal (ArmFull.Functions.AlignmentEnforced ()) s = some false

/-- Data memory at every EL0 resume is backed RAM and the page tables are protected (Doug D1709):
IsaWitness `DataMemoryBacked`. Linux maps page-table pages only in the kernel's linear map, never at
EL0, and E0E = 0 (`INIT_SCTLR_EL1_MMU_ON`, `CONFIG_CPU_LITTLE_ENDIAN=y`). The deployment excludes device mappings. That every mapped RAM byte is in the model's memory is a model premise. Evidence per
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

end OSWitness.Linux
end
