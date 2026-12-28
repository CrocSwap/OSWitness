/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.TableLaws
public import OSWitness.Linux.OS
public import OSWitness.Linux.Calls.B2Witness
public import OSWitness.Linux.Calls.RowGoodSve
/-!
# `linuxOS` laws from per-row facts: CallsFramed, RegionsFramed, RowsKeepOutput (B2, sve-v B6)

The hypothesis `hl`: every `linuxRowList` entry is `RowGood`, as an output call exactly when its number is in
`linuxOutputCalls`. From it, every row `linuxRow` returns is `RowGood` (`linuxRow_good`): listed rows
via `lookup`, census-unmodelled rows via `unmodelledRow_good` and `unmodelled_output_listed`, and the rows of
`uncoveredCalls` in the same way. The
three `linuxOS` laws, and owner/syncSet kept for every call (for B5 `FootprintsByCalls`), follow.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
namespace TableLaws
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem lookup_mem {α : Type} : ∀ (l : List (Nat × α)) (n : Nat) (a : α),
    l.lookup n = some a → (n, a) ∈ l
  | [], _, _, h => nomatch h
  | (m, b) :: l, n, a, h => by
    unfold List.lookup at h
    split at h
    · rename_i hb
      cases h
      have : n = m := by simpa using hb
      subst this
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem l n a h)

/-- An output-call row: good with `out` true when its number is listed. -/
theorem good_out {row : CallRow LinuxK Nat} {n : Nat} (h : RowGood true row)
    (hn : n ∈ linuxOutputCalls) : RowGood (decide (n ∈ linuxOutputCalls)) row := by
  simp only [hn, decide_true]; exact h

theorem linuxRow_good (hl : ∀ p ∈ linuxRowList, RowGood (decide (p.1 ∈ linuxOutputCalls)) p.2) (n : Nat) (row : CallRow LinuxK Nat)
    (h : linuxRow n = some row) : RowGood (decide (n ∈ linuxOutputCalls)) row := by
  unfold linuxRow at h
  split at h
  · rename_i row' hlk
    cases h
    exact hl _ (lookup_mem _ _ _ hlk)
  · split at h
    · rename_i c hc
      cases h
      have hmem := List.mem_of_find?_eq_some hc
      have hnr : c.nr = n := by simpa using List.find?_some hc
      cases ho : c.output
      · exact RowGood.mono _ (unmodelledRow_good false)
      · exact good_out (unmodelledRow_good true) (hnr ▸ B2Witness.unmodelled_output_listed c hmem ho)
    · obtain ⟨c, hc, hrow⟩ := Option.map_eq_some_iff.mp h
      subst hrow
      have hmem := List.mem_of_find?_eq_some hc
      have hnr : c.nr = n := by simpa using List.find?_some hc
      have hg := uncoveredRow_good c
      cases ho : c.output <;> rw [ho] at hg
      · exact RowGood.mono _ hg
      · exact good_out hg (hnr ▸ B2Witness.uncovered_output_listed c hmem ho)

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

theorem linuxOS_callsFramed_of (hl : ∀ p ∈ linuxRowList, RowGood (decide (p.1 ∈ linuxOutputCalls)) p.2) : (linuxOS vvar vdso fa).CallsFramed :=
  fun n row h i e u' hr => (linuxRow_good hl n row h i e u' hr).1

theorem linuxOS_regionsFramed_of (hl : ∀ p ∈ linuxRowList, RowGood (decide (p.1 ∈ linuxOutputCalls)) p.2) : (linuxOS vvar vdso fa).RegionsFramed :=
  fun n row h i e u' hr => (linuxRow_good hl n row h i e u' hr).2.1

theorem linuxOS_rowsKeepOutput_of (hl : ∀ p ∈ linuxRowList, RowGood (decide (p.1 ∈ linuxOutputCalls)) p.2) : (linuxOS vvar vdso fa).RowsKeepOutput := by
  intro n row h hn i e u' hr
  have hd : decide (n ∈ linuxOutputCalls) = false := decide_eq_false hn
  obtain ⟨hw, hso, hse⟩ := (linuxRow_good hl n row h i e u' hr).2.2.1 hd
  show (e.k'.written e.k'.stdoutObj, e.k'.written e.k'.stderrObj) =
    (i.k.written i.k.stdoutObj, i.k.written i.k.stderrObj)
  rw [hw, hso, hse]

/-- No call changes the footprint registry (for B5 `FootprintsByCalls`). -/
theorem linuxRow_ownerKept (hl : ∀ p ∈ linuxRowList, RowGood (decide (p.1 ∈ linuxOutputCalls)) p.2) (n : Nat) (row : CallRow LinuxK Nat)
    (h : linuxRow n = some row) (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (hr : row i (.done e u')) : OwnerKept i.k e.k' :=
  (linuxRow_good hl n row h i e u' hr).2.2.2

/-! ## The table: every listed row is good, so the laws hold for `linuxOS` -/

/-- Every `linuxRowList` entry (per-call, `After`, `Ids` and `Execve` rows from `TableLaws`, space, signal and
lifecycle rows from `RowGoodSve`, `restart_syscall` as `unmodelledRow false`). Only `ioctl` (29), `write` (64) and
`writev` (66) are output calls in the list. -/
theorem linuxRowList_good :
    ∀ p ∈ linuxRowList, RowGood (decide (p.1 ∈ linuxOutputCalls)) p.2 := by
  rw [linuxRowList, List.forall_mem_append, List.forall_mem_append]
  refine ⟨⟨?_, fun p hp => RowGood.mono _ (idRowList_good p hp)⟩, List.forall_mem_singleton.mpr (RowGood.mono _ execveRow_good)⟩
  simp only [afterRowList, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨RowGood.mono _ readRow_good, good_out writeRow_good (by decide),
    RowGood.mono _ openatRow_good, RowGood.mono _ closeRow_good, RowGood.mono _ fstatRow_good,
    RowGood.mono _ newfstatatRow_good, RowGood.mono _ clockGettimeRow_good,
    RowGood.mono _ clockGetresRow_good, RowGood.mono _ clockNanosleepRow_good,
    RowGood.mono _ unameRow_good, RowGood.mono _ getrusageRow_good, RowGood.mono _ getcpuRow_good,
    RowGood.mono _ getpidRow_good, RowGood.mono _ gettidRow_good, RowGood.mono _ sysinfoRow_good,
    RowGood.mono _ prlimit64Row_good, RowGood.mono _ getrandomRow_good, RowGood.mono _ dupRow_good,
    RowGood.mono _ eventfd2Row_good, RowGood.mono _ epollCreate1Row_good,
    RowGood.mono _ pipe2Row_good, RowGood.mono _ fcntlRow_good, good_out ioctlRow_good (by decide),
    RowGood.mono _ lseekRow_good, RowGood.mono _ getdents64Row_good,
    RowGood.mono _ readlinkatRow_good, RowGood.mono _ getcwdRow_good,
    RowGood.mono _ faccessatRow_good, RowGood.mono _ epollCtlRow_good,
    RowGood.mono _ epollPwaitRow_good, RowGood.mono _ shutdownRow_good,
    RowGood.mono _ mlockallRow_good, good_out writevRow_good (by decide),
    RowGood.mono _ schedSetschedulerRow_good, RowGood.mono _ schedGetschedulerRow_good,
    RowGood.mono _ schedGetparamRow_good, RowGood.mono _ schedSetaffinityRow_good,
    RowGood.mono _ schedGetaffinityRow_good, RowGood.mono _ schedYieldRow_good,
    RowGood.mono _ schedGetPriorityMaxRow_good, RowGood.mono _ schedGetPriorityMinRow_good,
    RowGood.mono _ prctlRow_good, RowGood.mono _ seccompRow_good,
    RowGood.mono _ mmapRow_good, RowGood.mono _ munmapRow_good, RowGood.mono _ mprotectRow_good,
    RowGood.mono _ brkRow_good, RowGood.mono _ madviseRow_good, RowGood.mono _ mremapRow_good,
    RowGood.mono _ sigactionRow_good, RowGood.mono _ sigprocmaskRow_good,
    RowGood.mono _ sigaltstackRow_good, RowGood.mono _ killRow_good, RowGood.mono _ tkillRow_good,
    RowGood.mono _ tgkillRow_good,
    RowGood.mono _ exitRow_good, RowGood.mono _ exitGroupRow_good,
    RowGood.mono _ setTidAddressRow_good, RowGood.mono _ setRobustListRow_good,
    RowGood.mono _ wait4Row_good, RowGood.mono _ waitidRow_good, RowGood.mono _ cloneRow_good,
    RowGood.mono _ clone3Row_good, RowGood.mono _ futexRow_good, RowGood.mono _ rseqRow_good,
    RowGood.mono _ (unmodelledRow_good false),
    RowGood.mono _ timerChangeRow_good, RowGood.mono _ timerChangeRow_good,
    RowGood.mono _ sigtimedwaitRow_good, RowGood.mono _ sigqueueRow_good, RowGood.mono _ unlockRow_good,
    RowGood.mono _ unlockRow_good, RowGood.mono _ unlockRow_good,
    RowGood.mono _ setrlimitRow_good, fun _ h => nomatch h⟩

theorem linuxOS_callsFramed : (linuxOS vvar vdso fa).CallsFramed :=
  linuxOS_callsFramed_of vvar vdso fa linuxRowList_good

theorem linuxOS_regionsFramed : (linuxOS vvar vdso fa).RegionsFramed :=
  linuxOS_regionsFramed_of vvar vdso fa linuxRowList_good

theorem linuxOS_rowsKeepOutput : (linuxOS vvar vdso fa).RowsKeepOutput :=
  linuxOS_rowsKeepOutput_of vvar vdso fa linuxRowList_good

/-- No call changes `owner` or `syncSet` (for B5 `FootprintsByCalls`). -/
theorem linuxCalls_ownerKept (n : Nat) (row : CallRow LinuxK Nat) (h : linuxRow n = some row)
    (i : CallInput LinuxK Nat) (e : CallEffect LinuxK) (u' : UserSide)
    (hr : row i (.done e u')) : e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet :=
  linuxRow_ownerKept linuxRowList_good n row h i e u' hr

end TableLaws
end OSWitness.Linux
end
