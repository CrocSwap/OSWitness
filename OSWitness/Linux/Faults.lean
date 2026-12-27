/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.FaultsDefs
/-!
# C3 for Linux: classification of EL0 exception entries (TODO C3-1)

arm64 Linux handles synchronous exceptions from EL0 in `el0t_64_sync_handler`
(`arch/arm64/kernel/entry-common.c:752`), by `ESR_EL1.EC`:
- data / instruction abort (EC 0x24 / 0x20): `do_mem_abort` → `do_page_fault`
  (`arch/arm64/mm/fault.c:556`, table at :866). An access the VMA set allows is resolved (the page
  is faulted in), or ends in `SIGBUS` (`VM_FAULT_SIGBUS` :745, external abort :878). An access the
  VMA set does not allow is `SIGSEGV` (:776), or `SIGBUS` if it is an alignment fault (:799-806). A stack
  page can also be `SIGSEGV`, if the stack can't grow (`mm/vma.c:3066-3088`). Not in the classification: an external abort on a
  table walk is `SIGKILL` (:881-885); cache maintenance (`DC CVAC`, `DC CIVAC`, `IC IVAU`) on a
  read-only page is resolved, although `ESR.WnR` is set (:534-537 tests `ESR.CM` too); an access to
  a guard page (`madvise` 102) is `SIGSEGV`, although the VMA set allows it.
- trapped system instruction (EC 0x18, `do_el0_sys`, `traps.c:814`): `MRS` of the ID space and of
  `CTR_EL0` is emulated (`Linux.Emulated`); any other trapped instruction is `SIGILL`. The
  cache-maintenance and `CNTVCT`/`CNTFRQ` hooks need traps the deployment leaves off
  (`SCTLR_EL1.UCI`, no timer erratum); the deployment instance states that (B6). Not covered: a program
  that asks for the counter trap itself (`PR_SET_TSC`, `traps.c:622`: `SIGSEGV`).
- `WFI` and `WFIT` (EC 0x01): NOT modelled correctly. Linux 7.0 leaves `nTWI` clear, so they trap,
  and `wfi_handler` (`traps.c:655`) skips the instruction without a signal. The classification here
  gives `SIGILL`. Don't use it for code with `WFI` or `WFIT`. `WFE` is not trapped (`nTWE` is set).
- unknown instruction (EC 0x00, `do_el0_undef`, `traps.c:455`): `SIGILL`. Its `try_emulate_mrs`
  path never applies on a chip with `FEAT_IDST` (GB10: `Chip/GB10/Data.lean`), where ID-space
  `MRS` traps as EC 0x18, if the instruction in memory is still the one that trapped (Linux reads it
  again, `traps.c:463`).
- BTI (0x0D) and FPAC (0x1C): `SIGILL` (`traps.c:490`, `:514`). GCS (0x2D): `SIGSEGV` (`:504`).
- PC or SP alignment (EC 0x22, 0x26): `SIGBUS`. Trapped floating point (EC 0x2C): `SIGFPE`.
- `BRK`, breakpoint, step, watchpoint (EC 0x3C, 0x30, 0x32, 0x34): `SIGTRAP`. `BRK #5` of an
  uprobe gives no signal; only root can set one (`NOPTRACE`).
- SVE or SME access (EC 0x19, 0x1D): the unit is enabled and the thread resumes with its user side
  unchanged (resolved). Not modelled: `SIGKILL` if the small allocation for the state fails.
- FP/SIMD access (EC 0x07): classified as resolved here, but Linux never resolves it
  (`do_fpsimd_acc`, `fpsimd.c:1418`: `SIGILL` without FP/SIMD, else `BUG()`). It does not occur
  while FP/SIMD is enabled for user mode, which the rule SIMD-ENABLED asks for.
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

theorem rseqRedirect_none (u u' : UserSide) : RseqRedirect none u u' := trivial

theorem rseqRedirect_of_critical {r : RseqReg} {u : UserSide} (u' : UserSide)
    (h : r.critical u.mem = none) : RseqRedirect (some r) u u' := by
  simp [RseqRedirect, h]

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
  · rcases (h.2 hw).1 with ⟨e, -⟩ | g
    · exact .inl e
    · exact .inr g

/-- The silent kernel state is the residency change `k1`, or `k1` with only its signal state
changed. -/
theorem silentK_sig {reg : Option RseqReg} {k : LinuxK} {tid : Nat} {k1 k' : LinuxK}
    {u u' : UserSide} (h : SilentK reg k tid k1 k' u u') : k' = k1 ∨ ∃ s, k' = withSig k1 s := by
  rcases silentK_kernel h with e | ⟨⟨ss, e, -⟩, -⟩
  · exact .inl e
  · exact .inr ⟨ss, e⟩

end OSWitness.Linux
end
