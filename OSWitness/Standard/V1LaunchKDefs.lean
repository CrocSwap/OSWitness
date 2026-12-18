/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.OSDefs
public import OSWitness.Standard.LaunchCfg
public import OSWitness.Deploy.V1Defs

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

end OSWitness.Standard.V1LaunchK
end
