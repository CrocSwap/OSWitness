/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Prctl
public import OSWitness.Linux.Calls.Sched
public import OSWitness.Linux.Calls.Read
public import OSWitness.Linux.Calls.Close
public import OSWitness.Linux.Calls.Openat
public import OSWitness.Linux.Calls.Fstat

@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- Every call lane B2 models with its own row. -/
def b2Modelled : List Nat :=
  [nrRead, nrWrite, nrOpenat, nrClose, nrFstat, nrNewfstatat, nrClockGettime, nrClockGetres,
   nrClockNanosleep, nrUname, nrGetrusage, nrGetcpu, nrGetpid, nrGettid, nrSysinfo, nrPrlimit64,
   nrGetrandom, nrDup, nrEventfd2, nrEpollCreate1, nrPipe2, nrFcntl, nrIoctl, nrLseek,
   nrGetdents64, nrReadlinkat, nrGetcwd, nrFaccessat, nrEpollCtl, nrEpollPwait, nrShutdown,
   nrMlockall, nrWritev, nrSchedSetscheduler, nrSchedGetscheduler, nrSchedGetparam,
   nrSchedSetaffinity, nrSchedGetaffinity, nrSchedYield, nrSchedGetPriorityMax,
   nrSchedGetPriorityMin, nrPrctl, nrSeccomp]

end OSWitness.Linux
end
