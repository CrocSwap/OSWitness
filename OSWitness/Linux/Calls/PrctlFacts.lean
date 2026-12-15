/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Prctl
public import OSWitness.Linux.Calls.Sched
public import OSWitness.Linux.Calls.Read
public import OSWitness.Linux.Calls.Close
public import OSWitness.Linux.Calls.Openat
public import OSWitness.Linux.Calls.Fstat
/-!
# `prctl` and `seccomp`: non-vacuity (A-F11)

* A failed `seccomp` never installs a filter.
* A successful `PR_SET_NO_NEW_PRIVS` always sets `noNewPrivs`.
* No `prctl` changes the output (`written`).
* The permissive list and the modelled list are disjoint, and no number is modelled twice.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem seccompRow_err_keeps {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    {n : Nat} (h : seccompRow i (.done e u')) (err : e.ret = .err n) :
    e.k'.seccompFilters = i.k.seccompFilters := by
  obtain ⟨e', u'', hd, -, -, -, hm⟩ := h
  cases hd
  rw [err] at hm
  rw [hm.2]

theorem prctlRow_noNewPrivs {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    {v : BitVec 64} (h : prctlRow i (.done e u')) (ok : e.ret = .ok v)
    (opt : fdArg (i.args 0) = prSetNoNewPrivs) : e.k'.noNewPrivs = true := by
  obtain ⟨e', u'', hd, -, -, hm⟩ := h
  cases hd
  rw [ok] at hm
  simp only [opt, prSetNoNewPrivs, prSetDumpable, ↓reduceIte] at hm
  rw [hm.2.2.2.2.2.2.2]

theorem prctlRow_keeps_output {i : CallInput LinuxK Nat} {e : CallEffect LinuxK}
    {u' : UserSide} (h : prctlRow i (.done e u')) : e.k'.written = i.k.written := by
  obtain ⟨e', u'', hd, -, -, hm⟩ := h
  cases hd
  rcases hret : e.ret with v | n <;> simp only [hret] at hm
  · by_cases h1 : fdArg (i.args 0) = prSetDumpable
    · simp only [h1, ↓reduceIte] at hm; rw [hm.2.2.2.2]
    by_cases h2 : fdArg (i.args 0) = prSetNoNewPrivs
    · simp only [h2, ↓reduceIte] at hm; rw [hm.2.2.2.2.2.2.2]
    by_cases h3 : fdArg (i.args 0) = prSetThpDisable
    · simp only [h3, ↓reduceIte] at hm; rw [hm.2.2.2]
    by_cases h4 : fdArg (i.args 0) = prGetTaggedAddrCtrl
    · simp only [h4, ↓reduceIte] at hm; rw [hm.2.2]
    simp only [h1, h2, h3, h4, ↓reduceIte] at hm
    obtain ⟨-, fds, regions, stored, lazyFree, dumpable, filters, strict, startBrk, brk, pk, tg, hk⟩ := hm
    rw [hk]
  · rw [hm.2.1]

/-- Every call lane B2 models with its own row. -/
def b2Modelled : List Nat :=
  [nrRead, nrWrite, nrOpenat, nrClose, nrFstat, nrNewfstatat, nrClockGettime, nrClockGetres,
   nrClockNanosleep, nrUname, nrGetrusage, nrGetcpu, nrGetpid, nrGettid, nrSysinfo, nrPrlimit64,
   nrGetrandom, nrDup, nrEventfd2, nrEpollCreate1, nrPipe2, nrFcntl, nrIoctl, nrLseek,
   nrGetdents64, nrReadlinkat, nrGetcwd, nrFaccessat, nrEpollCtl, nrEpollPwait, nrShutdown,
   nrMlockall, nrWritev, nrSchedSetscheduler, nrSchedGetscheduler, nrSchedGetparam,
   nrSchedSetaffinity, nrSchedGetaffinity, nrSchedYield, nrSchedGetPriorityMax,
   nrSchedGetPriorityMin, nrPrctl, nrSeccomp]

/-- No call gets both its own row and the permissive one. -/
theorem unmodelled_disjoint_b2 : ∀ c ∈ unmodelledCalls, c.nr ∉ b2Modelled := by decide

theorem b2Modelled_nodup : b2Modelled.Nodup := by decide

end OSWitness.Linux
end
