/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.AuxvLaunchFacts
/-!
# B5: the Linux launch is satisfiable (boss, reviewer-3 B5-M3)

A concrete Sail `State` and `LinuxK` satisfy `linuxLaunch.init`, so `LaunchShape` holds of a real
state and `Deploy/Premise.lean`'s launch premise is not vacuous for Linux. The state is the
default register file with the launch values: EL0 AArch64, no single-step, BTYPE 0, DIT 0,
SSBS 1, X0-X30, V0-V31, FPCR, FPSR, TPIDR_EL0, TPIDRRO_EL0, NZCV and SP zero, PC = `AT_ENTRY` = 0
(a static image: `AT_BASE` 0), and the PAC keys whatever the bank holds, which `K` records. `K` has one
thread, empty stdout/stderr on fds 1 and 2, an empty heap at 0, and the complete auxv with
`AT_PAGESZ` 4096.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux.B5Witness
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

private def launchRegs0 : ArmFull.Regs :=
  { (default : ArmFull.Regs) with
    gpr := Vector.replicate 31 0#64
    _Z := Vector.replicate 32 0#2048
    FPCR := 0#64
    FPSR := 0#64
    SP_EL0 := 0#64
    _PC := 0#64
    bank_BitVec_64 := fun _ => 0#64
    PSTATE := { (default : ArmFull.Regs).PSTATE with
      EL := 0#2, nRW := 0#1, SS := 0#1, BTYPE := 0#2, DIT := 0#1, SSBS := 1#1,
      N := 0#1, Z := 0#1, C := 0#1, V := 0#1 } }

private def launchState0 : State := { (default : State) with regs := launchRegs0 }

private def launchAuxv0 : List (Nat × BitVec 64) :=
  auxvTypes.map fun p => (p.2, if p.2 = 6 then 4096#64 else 0#64)

private def launchK0 : LinuxK where
  fds := fun n => if n = 1 then some ⟨1, false, true⟩ else if n = 2 then some ⟨2, false, true⟩ else none
  written := fun _ => []
  regions := fun _ => none
  stored := fun _ => none
  lazyFree := fun _ => False
  waiting := fun _ => none
  discards := fun _ => false
  tgid := 1
  rlimits := fun _ => (0, 0)
  dumpable := true
  noNewPrivs := false
  mlockedAll := false
  seccompFilters := []
  seccompStrict := false
  startBrk := 0
  brk := 0
  stackReserve := fun _ => False
  stdoutObj := 1
  stderrObj := 2
  threads := [1]
  sig := ⟨fun _ => ⟨0#64, 0#64, 0#64, 0#64⟩, fun _ => 0#64, fun _ => 0#64, 0#64, fun _ => ⟨0#64, 0, 0#32⟩⟩
  auxv := launchAuxv0
  rseqReg := fun _ => none
  clearChildTid := fun _ => none
  robustList := fun _ => none
  pid := 1
  children := []
  saved := fun _ => none
  pacKeys := fun _ => pacKeysOf launchState0
  taggedAddrCtrl := fun _ => 0#64
  owner := fun _ => none
  syncSet := fun _ => False
  declaredBy := fun _ => none

/-- A concrete state, kernel state and thread satisfy the Linux launch (so `LaunchShape`'s
hypothesis is satisfiable: `linuxLaunch_shape`). -/
theorem linuxLaunch_init_admits : ∃ s k tid, linuxLaunch.init s k tid := by
  refine ⟨launchState0, launchK0, 1, ⟨?_, ?_, ?_, rfl, rfl, Or.inr rfl, rfl⟩⟩
  · refine ⟨fun j => ?_, fun j => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, rfl,
      fun _ => by decide⟩
    · show launchRegs0.gpr[j] = 0#64
      simp [launchRegs0]
    · show (launchRegs0._Z[j]).extractLsb' 0 128 = 0#128
      simp [launchRegs0]
  · refine ⟨rfl, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, by decide, ?_, by decide,
      fun _ h => h.elim, rfl, fun _ _ _ => ⟨Or.inl rfl, rfl, rfl, rfl⟩⟩
    unfold AuxvComplete
    simp only [launchK0, launchAuxv0, List.map_map]
    rfl
  · exact ⟨rfl, rfl, rfl⟩

/-- The same with SSBS 0, as on a host with `ssbd=force-on` (arch/arm64/kernel/proton-pack.c:656-661, D4701). -/
theorem linuxLaunch_init_admits_ssbs0 :
    ∃ s k tid, linuxLaunch.init s k tid ∧ s.regs.PSTATE.SSBS = 0#1 := by
  obtain ⟨s, k, tid, regs, launch, base, bt, dit, -, keys⟩ := linuxLaunch_init_admits
  exact ⟨{ s with regs := { s.regs with PSTATE := { s.regs.PSTATE with SSBS := 0#1 } } }, k, tid,
    ⟨regs, launch, base, bt, dit, Or.inl rfl, keys⟩, rfl⟩

end OSWitness.Linux.B5Witness
end
