/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CallDefs
public import OSWitness.Linux.OSDefs

@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-- Every signal with a handler (neither `SIG_DFL` nor `SIG_IGN`) is blocked for `tid` and
terminates or dumps core by default. -/
def HandledBlocked (k : LinuxK) (tid : Nat) : Prop :=
  ∀ n, (k.sig.action n).handler ≠ sigDfl → (k.sig.action n).handler ≠ sigIgn →
    k.sig.blocked tid &&& sigBit n ≠ 0#64 ∧
      (linuxDefault ⟨n⟩ = .terminate ∨ linuxDefault ⟨n⟩ = .core)

/-- J4's quiet predicate for thread `tid` and footprint `F`. -/
structure LinuxQuiet (tid : Nat) (F : VA → Prop) (k : LinuxK) (u : UserSide) : Prop where
  handled : HandledBlocked k tid
  single : k.threads = [tid]
  rseq : ∀ a, k.rseqReg tid = some a →
    readLE (space.content k u) (a.1 + 8#64) 8 = some 0 ∧
      ∀ va, F va → ¬ InBuffersT (linuxRseq a.1).kernelFields va
  /-- The `rseq_cs` field of the registered area lies in the low half (bit 55 clear), so a
  low-half read frame covers the quiet read (l6-prove, `linuxQuiet_of_memLow`). Real Linux:
  rseq() rejects an area failing `access_ok` (kernel/rseq.c:420), i.e. not below TASK_SIZE.
  Any arm64 VA_BITS ≤ 52 gives TASK_SIZE ≤ 2^52 and so bit 55 clear; GB10's 7.0.0-1019 kernel
  has CONFIG_ARM64_VA_BITS=48 (TASK_SIZE = 2^48). -/
  low : ∀ a, k.rseqReg tid = some a → ∀ i < 8, (a.1 + 8#64 + BitVec.ofNat 64 i).getLsbD 55 = false
  lazy : ∀ va, F va → ¬ k.lazyFree va

/-- The refinement of the silent event and the resolved fault queued for Doug: outside the rseq
kernel fields the content is kept or a lazy-free byte reads `0`; `rseq_cs` is unchanged or `0`;
no lazy-free page is added. -/
def ResidencyRefined (tid : Nat) : Prop :=
  (∀ u k u' k', (gb10Faults linuxRseqOf).silent u k tid u' k' →
    (∀ va, (∀ a, k.rseqReg tid = some a → ¬ InBuffersT (linuxRseq a.1).kernelFields va) →
      space.content k' u' va = space.content k u va ∨
        (k.lazyFree va ∧ space.content k' u' va = some 0#8)) ∧
    (∀ a, k.rseqReg tid = some a →
      readLE (space.content k' u') (a.1 + 8#64) 8 = readLE (space.content k u) (a.1 + 8#64) 8 ∨
        readLE (space.content k' u') (a.1 + 8#64) 8 = some 0) ∧
    ∀ va, k'.lazyFree va → k.lazyFree va) ∧
  ∀ ent k k', (gb10Faults linuxRseqOf).resolve ent k tid k' → ∀ va, k'.lazyFree va → k.lazyFree va

variable {vvar vdso fa}

/-- The v1 dispositions: SIGBUS (7) and SIGSEGV (11) have a handler, every other signal is
`SIG_DFL` (runtime-arch m14: SigCgt = {7, 11}). -/
def v1Action (n : Nat) : Disposition :=
  if n = 7 ∨ n = 11 then ⟨0x1000#64, 0#64, 0#64, 0#64⟩ else ⟨0#64, 0#64, 0#64, 0#64⟩

/-- A v1-shaped kernel state: thread `tid` alone, every blockable signal blocked, the v1
dispositions, rseq registered at `area`, no lazy-free page. -/
def v1QuietK (tid : Nat) (area : VA) : LinuxK where
  fds := fun _ => none
  written := fun _ => []
  regions := fun _ => none
  stored := fun _ => none
  lazyFree := fun _ => False
  waiting := fun _ => none
  discards := fun _ => false
  tgid := tid
  rlimits := fun _ => (0, 0)
  dumpable := false
  noNewPrivs := true
  mlockedAll := true
  seccompFilters := []
  seccompStrict := false
  startBrk := 0
  brk := 0
  stackReserve := fun _ => False
  stdoutObj := 1
  stderrObj := 2
  threads := [tid]
  sig := ⟨v1Action, fun _ => ~~~unblockable, fun _ => 0#64, 0#64, fun _ => ⟨0#64, 0, 0#32⟩⟩
  auxv := []
  rseqReg := fun t => if t = tid then some (area, 32, 0#32) else none
  clearChildTid := fun _ => none
  robustList := fun _ => none
  pid := tid
  children := []
  saved := fun _ => none
  pacKeys := fun _ => pacKeysOf (default : State)
  taggedAddrCtrl := fun _ => 0#64
  owner := fun _ => none
  syncSet := fun _ => False
  declaredBy := fun _ => none

end OSWitness.Standard
end
