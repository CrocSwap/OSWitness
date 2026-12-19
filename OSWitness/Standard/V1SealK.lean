/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CallLinuxDefs
public import OSWitness.Linux.V1SignalsDefs
public import OSWitness.Linux.RseqRow

/-! D2656 O1 · the kernel record of the synthetic seal state. One thread `0`, the given filter
program installed, filter mode, no new privileges, not dumpable, `mlockall` recorded, every
blockable signal blocked, default dispositions, rseq registered at `area`, and the given region
table, stack reserve and stack limit. Not an observation: the joint witness instantiates it from
the pins (D2656 synthetic pins v1). -/
@[expose] public noncomputable section
namespace OSWitness.Linux.SealK
open OSWitness.Machine OSWitness.Contract OSWitness.Standard
set_option autoImplicit false

/-- The inputs of the seal record. -/
structure Pins where
  regions : VA → Option Region
  stackReserve : VA → Prop
  stackLimit : Nat
  filter : List Nat
  area : VA
  len : Nat
  sig : BitVec 32
  pacKeys : PacKeys

/-- The seal record of thread `0`. -/
def sealK (p : Pins) : LinuxK where
  fds := fun n => if n = 1 then some ⟨1, false, true⟩ else if n = 2 then some ⟨2, false, true⟩ else none
  written := fun _ => []
  regions := p.regions
  stored := fun _ => none
  lazyFree := fun _ => False
  waiting := fun _ => none
  discards := fun _ => false
  tgid := 0
  rlimits := fun n => if n = 3 then (p.stackLimit, p.stackLimit) else (0, 0)
  dumpable := false
  noNewPrivs := true
  mlockedAll := true
  seccompFilters := [p.filter]
  seccompStrict := false
  startBrk := 0
  brk := 0
  stackReserve := p.stackReserve
  stdoutObj := 1
  stderrObj := 2
  threads := [0]
  sig := ⟨fun _ => ⟨sigDfl, 0#64, 0#64, 0#64⟩, fun _ => ~~~unblockable, fun _ => 0#64, 0#64,
    fun _ => ⟨0#64, 0, 0#32⟩⟩
  auxv := []
  rseqReg := fun t => if t = 0 then some (p.area, p.len, p.sig) else none
  clearChildTid := fun _ => none
  robustList := fun _ => none
  pid := 0
  children := []
  saved := fun _ => none
  pacKeys := fun _ => p.pacKeys
  taggedAddrCtrl := fun _ => 0#64
  owner := fun _ => none
  syncSet := fun _ => False
  declaredBy := fun _ => none

variable (p : Pins)

theorem threads : (sealK p).threads = [0] := rfl
theorem dumpable : (sealK p).dumpable = false := rfl
theorem mlockedAll : (sealK p).mlockedAll = true := rfl
theorem filters : (sealK p).seccompFilters = [p.filter] := rfl
theorem mode : (sealK p).seccompStrict = false ∧ (sealK p).noNewPrivs = true := ⟨rfl, rfl⟩
theorem regions : (sealK p).regions = p.regions := rfl
theorem output : (sealK p).written = fun _ => [] := rfl
theorem allBlocked : AllBlockableBlocked (sealK p) 0 := rfl

theorem rseqReg : (sealK p).rseqReg 0 = some (p.area, p.len, p.sig) := rfl

theorem rseqOf : linuxRseqOf (sealK p) 0 = some (linuxRseq p.area) := rfl

theorem rlimitStack : ((sealK p).rlimits 3).1 = p.stackLimit := rfl

/-- No handler is installed, so the handled-blocked condition holds vacuously. -/
theorem handled : HandledBlocked (sealK p) 0 := fun _ h => absurd rfl h

theorem noSync (va : VA) : ¬ (sealK p).syncSet va := id

theorem noOwner (va : VA) (t : Nat) : (sealK p).owner va ≠ some t := nofun

theorem noLazy (va : VA) : ¬ (sealK p).lazyFree va := id

theorem vvarByte_iff (va : VA) : VvarByte (sealK p) va ↔
    ∃ r, p.regions va = some r ∧ (r.backing = .vvar ∨ ∃ n, r.backing = .kernelWritten n) ∧
      r.perms.write = false := Iff.rfl

/-- **D2656 O2.** The resume invariant of the seal record at thread `0`. The record parts are
`sealK`'s: the region table is `p.regions` and the keys are `p.pacKeys`. The state parts are facts
about the generated state `s`, supplied by the instance. -/
theorem resumeInv {s : IsaWitness.Std.State} (base : ResumeBase s) (map : MapWithin p.regions s)
    (keys : pacKeysOf s = p.pacKeys) (cfg : LinuxCfg s) (mem : LinuxMemBacked s) :
    linuxResumeInv s (sealK p) 0 :=
  ⟨base, map, keys, cfg, mem⟩

end OSWitness.Linux.SealK
end
