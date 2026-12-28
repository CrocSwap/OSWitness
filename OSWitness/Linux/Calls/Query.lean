/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.StackLimit
/-!
# Query calls: time, identity and resource queries (lane B2, D1589)

`queryRow out errnos` keeps `K` and edits no mapping. On success it returns 0 and writes exactly the buffers `out`
names. The bytes are opaque, since time, CPU and accounting are not modelled. On error each declared write is in
`out` (possibly empty or repeated): a `put_user`/`copy_to_user` can fault after an earlier buffer was written. A
NULL output pointer handled by `outBuf` names no buffer.

Rows: `clock_gettime` (113), `clock_getres` (114), `uname` (160), `getrusage` (165), `getcpu` (168), `sysinfo`
(179), `prlimit64` (261), `setrlimit` (164). Also `clock_nanosleep` (115), `getrandom` (278), `getpid` (172) and
`gettid` (178).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false


/-- The buffer `⟨p, len⟩` unless `p` is NULL. -/
def outBuf (p : BitVec 64) (len : Nat) : List Buffer := if p = 0 then [] else [⟨p, len⟩]

def queryRow (out : (Fin 6 → BitVec 64) → List Buffer) (errnos : List Nat) :
    CallRow LinuxK Nat := fun i r =>
  ∃ e u', r = .done e u' ∧ e.k' = i.k ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    (∀ b ∈ e.writes, b ∈ out i.args) ∧
    match e.ret with
    | .ok v => v = 0 ∧ e.writes = out i.args
    | .err n => n ∈ errnos

/-- `struct __kernel_timespec`. -/
def timespecSize : Nat := 16

def nrClockGettime : Nat := 113
def nrClockGetres : Nat := 114
def nrClockNanosleep : Nat := 115
def nrUname : Nat := 160
def nrGetrusage : Nat := 165
def nrGetcpu : Nat := 168
def nrGetpid : Nat := 172
def nrGettid : Nat := 178
def nrSysinfo : Nat := 179
def nrPrlimit64 : Nat := 261
def nrGetrandom : Nat := 278

/-- `clock_gettime(clk, tp)`: the buffer is always named (on Linux a NULL `tp` is `EFAULT`). -/
def clockGettimeWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, timespecSize⟩]
/-- `ENODEV`: an auxiliary clock (16-23) while disabled (kernel/time/timekeeping.c). Not covered, here and in
`clockGetresRow`: the clock of a device such as `/dev/ptp0` (kernel/time/posix-clock.c:248-283). GB10 has none. -/
def clockGettimeRow : CallRow LinuxK Nat := queryRow clockGettimeWrites [EINVAL, EFAULT, ENODEV]

/-- `clock_getres(clk, res)`: a NULL `res` is allowed and writes nothing. -/
def clockGetresWrites (args : Fin 6 → BitVec 64) : List Buffer := outBuf (args 1) timespecSize
def clockGetresRow : CallRow LinuxK Nat := queryRow clockGetresWrites [EINVAL, EFAULT, ENODEV]

/-- `struct new_utsname`: six 65-byte fields. -/
def utsnameSize : Nat := 390
def unameWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 0, utsnameSize⟩]
def unameRow : CallRow LinuxK Nat := queryRow unameWrites [EFAULT]

/-- `struct rusage` on arm64. -/
def rusageSize : Nat := 144
def getrusageWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 1, rusageSize⟩]
def getrusageRow : CallRow LinuxK Nat := queryRow getrusageWrites [EINVAL, EFAULT]

/-- `getcpu(cpu, node, unused)`: each non-NULL pointer receives an `unsigned int`. -/
def getcpuWrites (args : Fin 6 → BitVec 64) : List Buffer := outBuf (args 0) 4 ++ outBuf (args 1) 4
def getcpuRow : CallRow LinuxK Nat := queryRow getcpuWrites [EFAULT]

/-- `struct sysinfo` on arm64. -/
def sysinfoSize : Nat := 112
def sysinfoWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 0, sysinfoSize⟩]
def sysinfoRow : CallRow LinuxK Nat := queryRow sysinfoWrites [EFAULT]

/-- `prlimit64(pid, resource, new, old)` writes the old `struct rlimit64` when `old` is not NULL.
When `new` is not NULL, it may set the calling process's limit for `resource` (`LimitSet`).
Another process's limit is outside `K`. Linux sets the new limit first and copies the old one out after that
(kernel/sys.c:1792, :1801), so a call that fails with `EFAULT` at `old` may have set the limit (D4701).
An AppArmor profile can give `EACCES` (security/apparmor/resource.c:133-138). -/
def rlimitSize : Nat := 16
def prlimit64Reads (args : Fin 6 → BitVec 64) : List Buffer := outBuf (args 2) rlimitSize
def prlimit64Writes (args : Fin 6 → BitVec 64) : List Buffer := outBuf (args 3) rlimitSize
def prlimit64Row : CallRow LinuxK Nat := fun i r =>
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧
    (∀ b ∈ e.writes, b ∈ prlimit64Writes i.args) ∧
    match e.ret with
    | .ok v => v = 0 ∧ e.writes = prlimit64Writes i.args ∧
        ((e.mapEdits = [] ∧ e.k' = i.k) ∨ (i.args 2 ≠ 0 ∧ LimitSet (fdArg (i.args 1)) i.k e u'))
    | .err n => n ∈ [EPERM, ESRCH, EACCES, EFAULT, EINVAL] ∧
        ((e.mapEdits = [] ∧ e.k' = i.k) ∨
          (n = EFAULT ∧ i.args 2 ≠ 0 ∧ i.args 3 ≠ 0 ∧ LimitSet (fdArg (i.args 1)) i.k e u'))

def nrSetrlimit : Nat := 164

/-- `setrlimit(resource, new)` sets the process's own limit (kernel/sys.c:1515-1576, :1809-1816). An AppArmor profile can
give `EACCES`, as for `prlimit64`. After an error nothing has changed. -/
def setrlimitRow : CallRow LinuxK Nat := fun i r =>
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [] ∧
    match e.ret with
    | .ok v => v = 0 ∧ LimitSet (fdArg (i.args 0)) i.k e u'
    | .err n => n ∈ [EPERM, EACCES, EFAULT, EINVAL] ∧ e.mapEdits = [] ∧ e.k' = i.k

/-- `clock_nanosleep(clk, flags, req, rem)`: keeps `K` and returns 0 after the sleep (time is not modelled). On
`EINTR` or `EFAULT` (regardless of `flags`), the row may declare a non-NULL `rem` in `writes` (for relative sleeps
Linux copies remaining time, kernel/time/time.c). Other errors write nothing. It may restart (with any
`RestartKind`). An interrupted relative sleep that restarts first writes the remaining time to a non-NULL `rem`
(kernel/time/hrtimer.c `nanosleep_copyout`, then `-ERESTART_RESTARTBLOCK`). Its restart carries that write (D1596
(6)); the event frames it. -/
def clockNanosleepReads (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 2, timespecSize⟩]
def clockNanosleepWrites (args : Fin 6 → BitVec 64) : List Buffer := outBuf (args 3) timespecSize

def clockNanosleepRow : CallRow LinuxK Nat := fun i r =>
  (∃ e u', r = .done e u' ∧ e.k' = i.k ∧ e.mapEdits = [] ∧ e.Framed i.user u' ∧
    match e.ret with
    | .ok v => v = 0 ∧ e.writes = []
    | .err n => n ∈ [EINTR, EINVAL, EFAULT, EOPNOTSUPP, EPERM, ESRCH] ∧
        (e.writes = [] ∨ ((n = EINTR ∨ n = EFAULT) ∧ e.writes = clockNanosleepWrites i.args))) ∨
  (∃ kind ws u', r = .restart kind ws u' ∧ (ws = [] ∨ ws = clockNanosleepWrites i.args))

/-- `getrandom(buf, count, flags)`: opaque bytes, no descriptor (A-F6). It may also block or restart (regardless of
`GRND_NONBLOCK`). -/
def getrandomWrites (args : Fin 6 → BitVec 64) : List Buffer := [⟨args 0, (args 1).toNat⟩]
def getrandomRow : CallRow LinuxK Nat := fun i r =>
  outRead 0 1 [EAGAIN, EINTR, EINVAL, EFAULT] i r ∨
  (∃ key, r = .block key) ∨ (∃ kind u', r = .restart kind [] u')

/-- `getpid` returns the thread group id. -/
def getpidRow : CallRow LinuxK Nat := identity fun k _ => BitVec.ofNat 64 k.tgid

/-- `gettid` returns the calling thread's id. -/
def gettidRow : CallRow LinuxK Nat := identity fun _ tid => BitVec.ofNat 64 tid

end OSWitness.Linux
end
