/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Read
public import OSWitness.Linux.Calls.Write
public import OSWitness.Linux.Calls.Openat
public import OSWitness.Linux.Calls.Close
public import OSWitness.Linux.Calls.Fstat
public import OSWitness.Linux.Calls.Query
public import OSWitness.Linux.Calls.Sched
public import OSWitness.Linux.Calls.Fd
public import OSWitness.Linux.Calls.Prctl
public import OSWitness.Linux.Calls.Unmodelled
public import OSWitness.Linux.Calls.MmapFamilyLaws
public import OSWitness.Linux.Calls.Sigaction
public import OSWitness.Linux.Calls.Sigprocmask
public import OSWitness.Linux.Calls.Sigaltstack
public import OSWitness.Linux.Calls.Futex
public import OSWitness.Linux.Kill
public import OSWitness.Linux.Exit
public import OSWitness.Linux.ExitTid
public import OSWitness.Linux.Wait
public import OSWitness.Linux.Clone
public import OSWitness.Linux.RseqRow
public import OSWitness.Linux.Restart
public import OSWitness.Linux.SigReturn
public import OSWitness.Contract.Laws
/-!
# The Linux call table (`CallTable LinuxK Nat`), for the `linuxOS` assembly (B2, sve-v B6 request)

* `row`: every modelled arm64 number maps to its lane's row (`linuxRowList`); then the census's
  "may be called, unmodelled" numbers (`unmodelledCalls`) map to `unmodelledRow`; anything else is
  `none` (the spine returns ENOSYS). `rt_sigreturn` (139) has no row: the spine routes it through
  `signals.sigreturn` (D1598). `restart_syscall` (128) has no lane row yet: it gets the most
  permissive row, `unmodelledRow false` (D1589: an implemented call never gets ENOSYS).
* `seccomp`: strict mode allows exactly read, write, exit and rt_sigreturn and kills the thread
  otherwise (kernel/seccomp.c:1056-1084; arm64 defines no `__NR_uprobe`/`__NR_uretprobe`). With no
  filters, everything is allowed. With filters, the action is `filterAction filters n args`, a
  parameter: `seccompFilters` holds the programs as opaque words, and there is no BPF interpreter.
  TODO(B2/B6): define the v1 classifier from the signer's one filter (signal-census §6, decoded
  from `v1_filter` @0x549f0: an allow list, else KILL_PROCESS) and pin it in Deploy/V1 like
  `signerSha256`, so the over-approximation disappears for the signer.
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

/-- Every modelled call: arm64 number and row. -/
def linuxRowList : List (Nat × CallRow LinuxK Nat) :=
  [ -- B2: I/O, descriptors, queries, scheduling, prctl/seccomp
    (nrRead, readRow), (nrWrite, writeRow), (nrOpenat, openatRow), (nrClose, closeRow),
    (nrFstat, fstatRow), (nrNewfstatat, newfstatatRow), (nrClockGettime, clockGettimeRow),
    (nrClockGetres, clockGetresRow), (nrClockNanosleep, clockNanosleepRow), (nrUname, unameRow),
    (nrGetrusage, getrusageRow), (nrGetcpu, getcpuRow), (nrGetpid, getpidRow),
    (nrGettid, gettidRow), (nrSysinfo, sysinfoRow), (nrPrlimit64, prlimit64Row),
    (nrGetrandom, getrandomRow), (nrDup, dupRow), (nrEventfd2, eventfd2Row),
    (nrEpollCreate1, epollCreate1Row), (nrPipe2, pipe2Row), (nrFcntl, fcntlRow),
    (nrIoctl, ioctlRow), (nrLseek, lseekRow), (nrGetdents64, getdents64Row),
    (nrReadlinkat, readlinkatRow), (nrGetcwd, getcwdRow), (nrFaccessat, faccessatRow),
    (nrEpollCtl, epollCtlRow), (nrEpollPwait, epollPwaitRow), (nrShutdown, shutdownRow),
    (nrMlockall, mlockallRow), (nrWritev, writevRow),
    (nrSchedSetscheduler, schedSetschedulerRow), (nrSchedGetscheduler, schedGetschedulerRow),
    (nrSchedGetparam, schedGetparamRow), (nrSchedSetaffinity, schedSetaffinityRow),
    (nrSchedGetaffinity, schedGetaffinityRow), (nrSchedYield, schedYieldRow),
    (nrSchedGetPriorityMax, schedGetPriorityMaxRow),
    (nrSchedGetPriorityMin, schedGetPriorityMinRow), (nrPrctl, prctlRow), (nrSeccomp, seccompRow),
    -- C1 (B1): address space
    (nrMmap, mmapRow), (nrMunmap, munmapRow), (nrMprotect, mprotectRow), (nrBrk, brkRow),
    (nrMadvise, madviseRow), (nrMremap, mremapRow),
    -- B4: signals
    (nrRtSigaction, sigactionRow), (nrRtSigprocmask, sigprocmaskRow),
    (nrSigaltstack, sigaltstackRow), (nrKill, killRow), (nrTkill, tkillRow),
    (nrTgkill, tgkillRow),
    -- B5: threads, exit, futex, rseq
    (nrExit, exitRow), (nrExitGroup, exitGroupRow), (nrSetTidAddress, setTidAddressRow),
    (nrSetRobustList, setRobustListRow), (nrWait4, wait4Row), (nrWaitid, waitidRow),
    (nrClone, cloneRow), (nrClone3, clone3Row), (nrFutex, futexRow), (nrRseq, rseqRow),
    -- no lane row yet: the most permissive row
    (nrRestartSyscall, unmodelledRow false) ]

/-- The row of call `n`: modelled, else census-unmodelled, else none (ENOSYS). -/
def linuxRow (n : Nat) : Option (CallRow LinuxK Nat) :=
  match linuxRowList.lookup n with
  | some row => some row
  | none => (unmodelledCalls.find? (·.nr = n)).map fun c => unmodelledRow c.output

/-- Seccomp strict mode's allowed calls on arm64 (kernel/seccomp.c:1056 `mode1_syscalls`). -/
def seccompStrictAllowed : List Nat := [nrRead, nrWrite, nrExit, nrRtSigreturn]

/-- The seccomp decision. `filterAction` classifies a call under the installed filter programs. -/
def linuxSeccomp (filterAction : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (k : LinuxK) (n : Nat) (args : Fin 6 → BitVec 64) : SeccompAction :=
  if k.seccompStrict then (if n ∈ seccompStrictAllowed then .allow else .killThread)
  else if k.seccompFilters = [] then .allow
  else filterAction k.seccompFilters n args

def linuxCalls (filterAction : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) :
    CallTable LinuxK Nat where
  row := linuxRow
  seccomp := linuxSeccomp filterAction
  readsOf := fun _ _ => allMemory
  writesOf := fun _ _ => allMemory
  syncOf := linuxSyncOf
  syncCalls := [nrFutex]
  nrSigreturn := nrRtSigreturn
  enosys := ENOSYS
  eintr := EINTR
  sigsys := ⟨31⟩

/-! ## Laws -/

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

/-- No modelled number is also census-unmodelled, so `lookup` order does not hide a row. -/
theorem linuxRowList_nodup : (linuxRowList.map Prod.fst).Nodup := by decide

/-- `rt_sigreturn` has no row. -/
theorem linuxRow_sigreturn : linuxRow nrRtSigreturn = none := by decide

end OSWitness.Linux
end
