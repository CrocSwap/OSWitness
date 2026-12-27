/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Restart
public import OSWitness.Linux.Calls.Futex
public import OSWitness.Linux.Calls.MmapFamilyLaws
public import OSWitness.Linux.Calls.TableDefs
/-!
# The Linux call table (`CallTable LinuxK Nat`), for the `linuxOS` assembly (B2, sve-v B6 request)

* `row`: every modelled arm64 number maps to its lane's row (`linuxRowList`); then the census's
  "may be called, unmodelled" numbers (`unmodelledCalls`) map to `unmodelledRow`, and the
  32 numbers of `uncoveredCalls`, `ptrace` and `execveat` among them, to `uncoveredRow` (D4769); anything else is
  `none` (the spine returns ENOSYS). `rt_sigreturn` (139) has no row: the spine routes it through
  `signals.sigreturn` (D1598). `restart_syscall` (128) has no lane row yet: it gets the most
  permissive row, `unmodelledRow false` (D1589).
* `seccomp`: strict mode allows exactly read, write, exit and rt_sigreturn and kills the thread
  otherwise (kernel/seccomp.c:1056-1084; arm64 defines no `__NR_uprobe`/`__NR_uretprobe`). With no
  filters, everything is allowed. With filters, the action is `filterAction filters n args`, a
  parameter: `seccompFilters` holds the programs as opaque words. This table doesn't interpret them;
  Linux/Seccomp.lean has an evaluator for simple filters.
  The deployment consumer supplies the classifier for its own filters.
* Footprints, v1: `readsOf` and `writesOf` are `allMemory` for EVERY row: every entry of
  `linuxRowList` (all B2, C1, B4 and B5 rows, and restart_syscall) and every unmodelled row. That
  over-approximates soundly, and `RowWritesDeclared`/`RowReadsDeclared` hold outright
  (`linuxCalls_writesDeclared`, `linuxCalls_readsDeclared`). It also makes the B7 row
  noninterference vacuous for this table until the footprints are tightened.
  TODO(v2), per owner: B2 tightens its rows to the existing precise defs (`writeReads`,
  `readWrites`, `fstatWrites`, ...) with per-row proofs. C1 (mmap family), B4 (sigaction,
  sigprocmask, sigaltstack, kill family) and B5 (exit, wait, clone, futex, rseq, set_tid_address,
  set_robust_list) state their rows' buffers. `unmodelledRow` stays `allMemory` by design.
  `syncOf` is B5's `linuxSyncOf`; `syncCalls = [98]`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem inBuffers_allMemory (va : VA) : InBuffers allMemory va :=
  ⟨_, List.mem_singleton_self _, va.toNat, va.isLt, by simp⟩

/-- `RowWritesDeclared` for `linuxCalls`. -/
theorem linuxCalls_writesDeclared (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) :
    ∀ n row, (linuxCalls fa).row n = some row → ∀ i e u', row i (.done e u') →
      ∀ va, InBuffers e.writes va → InBuffers ((linuxCalls fa).writesOf n i.args) va :=
  fun _ _ _ _ _ _ _ va _ => inBuffers_allMemory va

/-- Inputs that agree on all of memory are equal. -/
theorem sameOutside_allMemory {i i' : CallInput LinuxK Nat} (h : SameOutside allMemory i i') :
    i' = i := by
  obtain ⟨ha, hk, ht, hr, hm, hmem⟩ := h
  have hu : i'.user = i.user := by
    have : i'.user.mem = i.user.mem := funext fun va => hmem va (inBuffers_allMemory va)
    cases hu' : i'.user; cases hu0 : i.user
    rw [hu'] at hr hm this; rw [hu0] at hr hm this
    simp only at hr hm this
    rw [hr, hm, this]
  cases i'; cases i
  simp only at ha hk ht hu
  rw [ha, hk, ht, hu]

/-- `RowReadsDeclared` for `linuxCalls`: with all of memory declared, the inputs coincide. -/
theorem linuxCalls_readsDeclared (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) :
    ∀ n row, (linuxCalls fa).row n = some row → ∀ i i',
      SameOutside ((linuxCalls fa).readsOf n i.args) i i' →
      (∀ e u', row i (.done e u') → ∃ u'', row i' (.done e u'') ∧
        ∀ va, InBuffers e.writes va → u''.mem va = u'.mem va) ∧
      (∀ key, row i (.block key) → row i' (.block key)) ∧
      (∀ kind ws u', row i (.restart kind ws u') → ∃ u'', row i' (.restart kind ws u'') ∧
        ∀ va, InBuffers ws va → u''.mem va = u'.mem va) ∧
      (∀ t, row i (.terminal t) → row i' (.terminal t)) := by
  intro n row _ i i' hs
  have h : i' = i := sameOutside_allMemory hs
  subst h
  exact ⟨fun e u' hr => ⟨u', hr, fun _ _ => rfl⟩, fun _ hr => hr,
    fun _ _ u' hr => ⟨u', hr, fun _ _ => rfl⟩, fun _ hr => hr⟩

/-- No number stands twice in `linuxRowList`, so `lookup` hides none of its rows. This says nothing about
`unmodelledCalls` and `uncoveredCalls`. -/
theorem linuxRowList_nodup : (linuxRowList.map Prod.fst).Nodup := by decide

/-- `rt_sigreturn` has no row. -/
theorem linuxRow_sigreturn : linuxRow nrRtSigreturn = none := by decide

end OSWitness.Linux
end
