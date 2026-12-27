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
public import OSWitness.Linux.Calls.Ids
public import OSWitness.Linux.Calls.Execve
public import OSWitness.Linux.Calls.MmapFamilyLawsDefs
public import OSWitness.Linux.Calls.Sigaction
public import OSWitness.Linux.Calls.Sigprocmask
public import OSWitness.Linux.Calls.Sigaltstack
public import OSWitness.Linux.Calls.FutexDefs
public import OSWitness.Linux.Kill
public import OSWitness.Linux.Exit
public import OSWitness.Linux.ExitTid
public import OSWitness.Linux.Wait
public import OSWitness.Linux.Clone
public import OSWitness.Linux.RseqRow
public import OSWitness.Linux.RestartDefs
public import OSWitness.Linux.SigReturn
public import OSWitness.Contract.Laws

/-!
# The table of Linux calls

A call other than rt_sigreturn that is in none of the lists `linuxRowList`, `unmodelledCalls` and
`uncoveredCalls` is said to return ENOSYS. The record of a run may end at a call in `uncoveredCalls` as not covered.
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
    (nrRestartSyscall, unmodelledRow false) ] ++ afterRowList ++ idRowList ++ [(nrExecve, execveRow)]

/-- The row of call `n`: modelled, else census-unmodelled, else not fully covered (D4769), else none (ENOSYS). -/
def linuxRow (n : Nat) : Option (CallRow LinuxK Nat) :=
  match linuxRowList.lookup n with
  | some row => some row
  | none =>
    match unmodelledCalls.find? (·.nr = n) with
    | some c => some (unmodelledRow c.output)
    | none => (uncoveredCalls.find? (·.nr = n)).map uncoveredRow

/-- Seccomp strict mode's allowed calls on arm64 (kernel/seccomp.c:1056 `mode1_syscalls`). -/
def seccompStrictAllowed : List Nat := [nrRead, nrWrite, nrExit, nrRtSigreturn]

/-- The seccomp decision. `filterAction` classifies a call under the installed filter programs. Strict mode
ends the thread by `do_exit(SIGKILL)`, without a core (kernel/seccomp.c:1084). -/
def linuxSeccomp (filterAction : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (k : LinuxK) (n : Nat) (args : Fin 6 → BitVec 64) : SeccompAction :=
  if k.seccompStrict then (if n ∈ seccompStrictAllowed then .allow else .killBySignal SIGKILL)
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

end OSWitness.Linux
end
