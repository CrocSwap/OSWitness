/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.AuxvLaunchFacts
public import OSWitness.Linux.OS
public import OSWitness.Standard.LaunchCfg
public import OSWitness.Deploy.V1
/-!
# A Linux launch kernel state for any launch-shaped state (TrustV witness, piece W6a)

`launchKFor s tid` is the B5 launch kernel record (one thread `tid`, empty stdout/stderr on fds 1
and 2, empty heap at 0, complete auxv with `AT_PAGESZ` 4096, no rseq registration) with every region
mapped read/write/exec anonymous (as `V1Witness`'s resume record) and the thread's PAC keys `s`'s.
If `s` has the launch register values (`LaunchRegs`), `ResumeBase`, BTYPE 0, DIT 0 and SSBS 1, then
`linuxLaunch.init s (launchKFor s tid) tid`. The card's witness state (surge's `LtbWitness.stC`)
supplies those facts by decision on its concrete registers.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1LaunchK
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

/-- The complete auxv with every value 0 except `AT_PAGESZ` = 4096 and `AT_ENTRY` = `entry`. -/
def launchAuxv (entry : BitVec 64) : List (Nat × BitVec 64) :=
  auxvTypes.map fun p => (p.2, if p.2 = 6 then 4096#64 else if p.2 = 9 then entry else 0#64)

/-- Read, write and execute, anonymous. -/
def fullRegion : Region := ⟨⟨true, true, true⟩, .anon⟩

/-- The launch kernel record for thread `tid` at `s`. -/
def launchKFor (s : State) (tid : Nat) : LinuxK where
  fds := fun n => if n = 1 then some ⟨1, false, true⟩ else if n = 2 then some ⟨2, false, true⟩ else none
  written := fun _ => []
  regions := fun _ => some fullRegion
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
  threads := [tid]
  sig := ⟨fun _ => ⟨0#64, 0#64, 0#64, 0#64⟩, fun _ => 0#64, fun _ => 0#64, 0#64, fun _ => ⟨0#64, 0, 0#32⟩⟩
  auxv := launchAuxv (userRegs s).pc
  rseqReg := fun _ => none
  clearChildTid := fun _ => none
  robustList := fun _ => none
  pid := 1
  children := []
  saved := fun _ => none
  pacKeys := fun _ => pacKeysOf s
  taggedAddrCtrl := fun _ => 0#64
  owner := fun _ => none
  syncSet := fun _ => False
  declaredBy := fun _ => none

theorem launchKFor_rseq (s : State) (tid t : Nat) : (launchKFor s tid).rseqReg t = none := rfl

theorem launchKFor_launchK (s : State) (tid : Nat) : LaunchK (launchKFor s tid) tid := by
  refine ⟨rfl, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, ?_, ?_, ?_, fun _ h => h.elim, rfl,
    fun _ _ _ => ⟨Or.inl rfl, rfl, rfl, rfl⟩⟩
  · show (0 : Nat) % pageSize = 0; decide
  · unfold AuxvComplete
    simp only [launchKFor, launchAuxv, List.map_map]
    rfl
  · show (6, 4096#64) ∈ launchAuxv (userRegs s).pc
    simp [launchAuxv, auxvTypes]

/-- **W6a.** A launch-shaped state is admitted by the Linux launch with `launchKFor`. -/
theorem launchKFor_init {s : State} {tid : Nat}
    (hr : LaunchRegs (userRegs s) (launchAuxv (userRegs s).pc)) (hb : ResumeBase s)
    (hbt : s.regs.PSTATE.BTYPE = 0#2) (hd : s.regs.PSTATE.DIT = 0#1) (hs : s.regs.PSTATE.SSBS = 1#1) :
    linuxLaunch.init s (launchKFor s tid) tid :=
  ⟨hr, launchKFor_launchK s tid, hb, hbt, hd, hs, rfl⟩

/-- `AT_ENTRY` is the PC, so the entry clause of `LaunchRegs` holds. -/
theorem launchAuxv_entry (pc : BitVec 64) : (9, pc) ∈ launchAuxv pc := by
  simp [launchAuxv, auxvTypes]

/-- No signal is deliverable to any thread at `launchKFor` (nothing pending). -/
theorem launchKFor_noDeliverable (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (s : State) (tid t : Nat)
    (sig : Signal) : ¬ (linuxOS vvar vdso fa).Deliverable (launchKFor s tid) t sig := by
  rintro ⟨hp, -⟩
  simp [linuxOS, linuxSignals, launchKFor] at hp

/-- D2129 non-vacuity: the witness launch record carries v1's launch configuration facts. -/
theorem launchKFor_launchCfgK (path : List UInt8) (fp : State → List OSWitness.Contract.Buffer)
    (s : State) (tid : Nat) :
    LaunchCfgK (OSWitness.Deploy.V1.v1LaunchCfg path fp) (launchKFor s tid) tid :=
  ⟨rfl, rfl, rfl, fun n _ _ => by simp [launchKFor, OSWitness.Deploy.V1.v1LaunchCfg, sigIgn]⟩

end OSWitness.Standard.V1LaunchK
end
