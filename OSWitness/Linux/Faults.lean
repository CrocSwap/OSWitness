/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
public import OSWitness.Contract.Rseq
public import OSWitness.Linux.Rseq
public import OSWitness.Linux.RseqRow
/-!
# C3 for Linux: classification of EL0 exception entries (TODO C3-1)

arm64 Linux handles synchronous exceptions from EL0 in `el0t_64_sync_handler`
(`arch/arm64/kernel/entry-common.c:752`), by `ESR_EL1.EC`:
- data / instruction abort (EC 0x24 / 0x20): `do_mem_abort` → `do_page_fault`
  (`arch/arm64/mm/fault.c:556`, table at :866). An access the VMA set allows is resolved (the page
  is faulted in), or ends in `SIGBUS` (`VM_FAULT_SIGBUS` :745, external abort :878). An access the
  VMA set does not allow is `SIGSEGV` (:776).
- trapped system instruction (EC 0x18, `do_el0_sys`, `traps.c:814`): `MRS` of the ID space and of
  `CTR_EL0` is emulated (`Linux.Emulated`); any other trapped instruction is `SIGILL`. The
  cache-maintenance, `CNTVCT`/`CNTFRQ` and `WFI` hooks need traps the deployment leaves off
  (`SCTLR_EL1.UCI`, no timer erratum, `nTWI`); the deployment instance states that (B6).
- unknown instruction (EC 0x00, `do_el0_undef`, `traps.c:455`): `SIGILL`. Its `try_emulate_mrs`
  path never applies on a chip with `FEAT_IDST` (GB10: `Chip/GB10/Data.lean`), where ID-space
  `MRS` traps as EC 0x18.
- BTI (0x0D) and FPAC (0x1C): `SIGILL` (`traps.c:490`, `:514`). GCS (0x2D): `SIGSEGV` (`:504`).
- PC or SP alignment (EC 0x22, 0x26): `SIGBUS`. Trapped floating point (EC 0x2C): `SIGFPE`.
- `BRK`, breakpoint, step, watchpoint (EC 0x3C, 0x30, 0x32, 0x34): `SIGTRAP`.
- FP/SIMD, SVE or SME access (EC 0x07, 0x19, 0x1D): the unit is enabled and the thread resumes
  with its user side unchanged (resolved).
- MOPS (EC 0x27, `do_el0_mops`) rewrites the copy registers; no C3 class states that, so it has no
  class here. GB10 has no `FEAT_MOPS`. TODO(C3, flag to boss).
- any other EC: `el0_inv` → `bad_el0_sync` (`traps.c:889`) gives `SIGILL`.
An asynchronous entry (`Entry.kind` IRQ, FIQ, SError; D1596) is silent: `el0t_64_irq_handler`,
`_fiq_`, `_error` (`do_serror`: a non-fatal RAS SError is consumed; a fatal one panics).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def SIGILL : Signal := ⟨4⟩
def SIGTRAP : Signal := ⟨5⟩
def SIGBUS : Signal := ⟨7⟩
def SIGFPE : Signal := ⟨8⟩
def SIGSEGV : Signal := ⟨11⟩

/-- Synchronous exception classes from EL0 that arm64 Linux handles (ESR_ELx.EC). -/
def syncECs : List (BitVec 6) :=
  [0x00, 0x07, 0x0D, 0x15, 0x18, 0x19, 0x1C, 0x1D, 0x20, 0x22, 0x24, 0x26, 0x27, 0x2C, 0x2D,
   0x30, 0x32, 0x34, 0x3C]

/-- The signal of an EC whose entry is never resolved or emulated. -/
def ecSignal (ec : BitVec 6) : Option Signal :=
  if ec = 0x00#6 ∨ ec = 0x0D#6 ∨ ec = 0x1C#6 then some SIGILL
  else if ec = 0x2D#6 then some SIGSEGV
  else if ec = 0x22#6 ∨ ec = 0x26#6 then some SIGBUS
  else if ec = 0x2C#6 then some SIGFPE
  else if ec = 0x3C#6 ∨ ec = 0x30#6 ∨ ec = 0x32#6 ∨ ec = 0x34#6 then some SIGTRAP
  else none

/-- Unit-access traps (FP/SIMD, SVE, SME): enable and resume. -/
def accessTrapEC (ec : BitVec 6) : Bool := ec == 0x07#6 || ec == 0x19#6 || ec == 0x1D#6

/-- A synchronous tag-check fault (`ESR.DFSC` = 0x11, `arch/arm64/mm/fault.c:879`
`do_tag_check_fault`): `SIGSEGV` (`SEGV_MTESERR`) on an access the region allows. Reachable only on
`PROT_MTE` memory with tag checking on; GB10 has it off (ledger m6). -/
def tagCheckFault (ent : Entry) : Bool := ent.ec == 0x24#6 && ent.esr.extractLsb' 0 6 == 0x11#6

/-- Linux C3 classification, given which trapped `MRS` words the kernel emulates (`emulates`,
`Linux.Emulated`). -/
def classifyWith (emulates : Entry → Prop) (ent : Entry) (k : LinuxK) (_ : Nat) :
    FaultClass → Prop := fun c =>
  if ent.kind = .sync then
    match faultAccess ent with
    | some (va, acc) =>
        (space.Allows k va acc ∧ (c = .resolved ∨ c = .unresolved SIGBUS ∨
          (tagCheckFault ent = true ∧ c = .unresolved SIGSEGV))) ∨
        (¬ space.Allows k va acc ∧ c = .unresolved SIGSEGV)
    | none =>
        if ent.ec = 0x18#6 then (emulates ent ∧ c = .emulated) ∨ (¬ emulates ent ∧ c = .unresolved SIGILL)
        else if accessTrapEC ent.ec then c = .resolved
        else match ecSignal ent.ec with
          | some sig => c = .unresolved sig
          | none => ent.ec ∉ syncECs ∧ c = .unresolved SIGILL
  else
    -- IRQ / FIQ: `el0_interrupt`; SError: `do_serror` (a fatal RAS SError panics the machine, not
    -- modelled). The stale `ec`/`far` say nothing (`faultAccess` is sync-only, D1602).
    c = .silent

/-- A resolved fault changes only residency (`stored`, `lazyFree`) and may use up stack-growth
pages (`expand_stack`, `mm/mmap.c`: the `stackReserve` pages it grows over stop being reserve; B1).
It marks no new page lazy-free: only `MADV_FREE` (a call row) does (D-SPINE-A, Doug option A). -/
def resolve (_ : Entry) (k : LinuxK) (_ : Nat) (k' : LinuxK) : Prop :=
  ∃ st lz sr, (∀ va, sr va → k.stackReserve va) ∧ (∀ va, lz va → k.lazyFree va) ∧
    k' = { space.setResidency k st lz with stackReserve := sr }

/-- A residency change keeps every byte the process owns outside `kernel`, except that a
lazy-free byte may read as zero (A-F2 d: reclaim of an `MADV_FREE` page discards it). Reclaim,
migration, THP and NUMA balancing move bytes between memory and backing store unchanged
(D-SPINE-A, Doug option A). -/
def ContentKept (kernel : VA → Prop) (k : LinuxK) (u : UserSide) (k' : LinuxK) (u' : UserSide) :
    Prop :=
  ∀ va, ¬ kernel va →
    space.content k' u' va = space.content k u va ∨
      (k.lazyFree va ∧ space.content k' u' va = some 0#8)

/-- The kernel fields of the thread's rseq registration `reg` are writable in the region set of
`k`: a `put_user` to any of their bytes succeeds. With no registration, nothing is stored. -/
def RseqWritable (reg : Option RseqReg) (k : LinuxK) : Prop :=
  match reg with
  | none => True
  | some r => ∀ va, InBuffers r.kernelFields va → space.Allows k va .write

/-- Linux's rseq kernel fields lie in the 32-byte `struct rseq` at `area`: when every byte of it is
in a writable region, they are writable. -/
theorem rseqWritable_linux (area : VA) (k : LinuxK)
    (hw : ∀ a, (⟨area, 32⟩ : Buffer).Contains a → ∃ r, k.regions a = some r ∧ r.perms.write = true) :
    RseqWritable (some (linuxRseq area)) k := by
  rintro va ⟨b, hb, i, hi, rfl⟩
  apply hw
  simp only [linuxRseq, List.mem_cons, List.not_mem_nil, or_false] at hb
  have off : ∀ (o : Nat), o + i < 32 → (⟨area, 32⟩ : Buffer).Contains
      (area + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o h =>
    ⟨o + i, h, by rw [BitVec.add_assoc, BitVec.ofNat_add]⟩
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp only at hi ⊢
  · exact ⟨i, show i < 32 by omega, rfl⟩
  · exact off 4 (by omega)
  · exact off 8 (by omega)
  · exact off 20 (by omega)
  · exact off 24 (by omega)

/-- `force_sig(SIGSEGV)` on thread `tid` from `k` (`kernel/signal.c` `force_sig_info_to_task`,
`HANDLER_CURRENT`): `RseqRow.rseqForcedSegv`, and SIGSEGV's handler becomes `SIG_DFL` if SIGSEGV
was blocked or ignored, else is kept. -/
def SilentSegv (k k' : LinuxK) (tid : Nat) : Prop :=
  rseqForcedSegv k k' tid ∧
    (k'.sig.action 11).handler =
      if k.sig.blocked tid &&& sigBit 11 ≠ 0#64 ∨ (k.sig.action 11).handler = sigIgn then sigDfl
      else (k.sig.action 11).handler

/-- Linux's fixup, which the contract's `RseqUpdate` only allows: inside the critical section
`reg` names, PC moves to its abort address (`rseq_update_user_cs`, `include/linux/rseq_entry.h:341-342`).
-/
def RseqRedirect (reg : Option RseqReg) (u u' : UserSide) : Prop :=
  match reg with
  | none => True
  | some r =>
    match r.critical u.mem with
    | some (start, len, abort) =>
        start ≤ u.regs.pc.toNat ∧ u.regs.pc.toNat < start + len →
          u'.regs = { u.regs with pc := BitVec.ofNat 64 abort }
    | none => True

theorem rseqRedirect_none (u u' : UserSide) : RseqRedirect none u u' := trivial

theorem rseqRedirect_of_critical {r : RseqReg} {u : UserSide} (u' : UserSide)
    (h : r.critical u.mem = none) : RseqRedirect (some r) u u' := by
  simp [RseqRedirect, h]

/-- The kernel-state and register part of a silent event after the residency change `k1`. When the
rseq kernel fields are not writable, `SIGSEGV` is forced (`SilentSegv`) and the registers are kept:
in 7.0 `rseq_update_usr` (`rseq_entry.h:521-545`) does the id stores, then `rseq_cs := 0`, and only
then sets the PC, so a failing store returns before the PC moves (burn-5 C2). When they are writable,
either the state is kept with the fixup (`RseqRedirect`) or a store still fails (OOM, HWPOISON, an
unhandled userfaultfd range, a shared file page beyond EOF; burn-5 C1) as in the other case. -/
def SilentK (reg : Option RseqReg) (k : LinuxK) (tid : Nat) (k1 k' : LinuxK) (u u' : UserSide) :
    Prop :=
  (RseqWritable reg k → (k' = k1 ∧ RseqRedirect reg u u') ∨
      (SilentSegv k1 k' tid ∧ u'.regs = u.regs)) ∧
    (¬ RseqWritable reg k → SilentSegv k1 k' tid ∧ u'.regs = u.regs)

/-- With writable rseq kernel fields and the fixup, the silent kernel state is the residency
change. -/
theorem silentK_of_writable {reg : Option RseqReg} {k : LinuxK} {tid : Nat} {u u' : UserSide}
    (k1 : LinuxK) (hw : RseqWritable reg k) (hr : RseqRedirect reg u u') :
    SilentK reg k tid k1 k1 u u' :=
  ⟨fun _ => .inl ⟨rfl, hr⟩, fun h => (h hw).elim⟩

/-- The silent kernel state is `k1`, or `k1` after `force_sig(SIGSEGV)`. -/
theorem silentK_kernel {reg : Option RseqReg} {k : LinuxK} {tid : Nat} {k1 k' : LinuxK}
    {u u' : UserSide} (h : SilentK reg k tid k1 k' u u') : k' = k1 ∨ SilentSegv k1 k' tid := by
  by_cases hw : RseqWritable reg k
  · rcases h.1 hw with ⟨e, -⟩ | ⟨g, -⟩
    · exact .inl e
    · exact .inr g
  · exact .inr (h.2 hw).1

/-- The silent kernel state is the residency change `k1`, or `k1` with only its signal state
changed. -/
theorem silentK_sig {reg : Option RseqReg} {k : LinuxK} {tid : Nat} {k1 k' : LinuxK}
    {u u' : UserSide} (h : SilentK reg k tid k1 k' u u') : k' = k1 ∨ ∃ s, k' = withSig k1 s := by
  rcases silentK_kernel h with e | ⟨⟨ss, e, -⟩, -⟩
  · exact .inl e
  · exact .inr ⟨ss, e⟩

/-- A silent event (interrupt, preemption, migration): the thread's rseq update (A-F4) and a
residency change; `rseqOf` is the thread's rseq registration. The residency change keeps content
outside the thread's `struct rseq` (`ContentKept`), marks no new page lazy-free, and the kernel
writes only 0 to `rseq_cs` (`RseqCsOnlyZero`) (D-SPINE-A, Doug option A).
The kernel stores to the thread's rseq kernel fields with `put_user` on the way back to user
(`rseq_update_cpu_node_id`, `rseq_ip_fixup`; `include/linux/rseq_entry.h` in 7.0). When every byte
of them is writable in the region set (`RseqWritable`; `put_user` faults a writable, non-resident
page in), the kernel state is the residency change or (a store can still fail) `SIGSEGV` forced; otherwise
the store fails and the kernel forces `SIGSEGV` on the thread (`SilentSegv`), which `ReturnToUser` then delivers (Doug D2276). -/
def silentWith (rseqOf : LinuxK → Nat → Option RseqReg) (u : UserSide) (k : LinuxK) (tid : Nat)
    (u' : UserSide) (k' : LinuxK) : Prop :=
  RseqUpdate (rseqOf k tid) u u' ∧
    (∃ st lz, SilentK (rseqOf k tid) k tid (space.setResidency k st lz) k' u u') ∧
    ContentKept (fun va => ∃ a, k.rseqReg tid = some a ∧ InBuffersT (linuxRseq a.1).kernelFields va)
      k u k' u' ∧
    (∀ a, k.rseqReg tid = some a → RseqCsOnlyZero a.1 (space.content k u) (space.content k' u')) ∧
    ∀ va, k'.lazyFree va → k.lazyFree va

/-- The Linux C3 spec, given the emulated set and value relation (`Linux.Emulated`) and the
threads' rseq registrations. -/
def faultsWith (emulates : Entry → Prop) (value : Entry → LinuxK → BitVec 64 → Prop)
    (rseqOf : LinuxK → Nat → Option RseqReg) : FaultSpec LinuxK Nat where
  classify := classifyWith emulates
  emulatedValue := value
  resolve := resolve
  silent := silentWith rseqOf

end OSWitness.Linux
end
