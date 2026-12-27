/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Signals
/-!
# C8 for Linux: exits and observable output (D1540 item 6, D1542, A-F9)

Observable output is the ordered bytes written to the objects fd 1 and fd 2 named at launch
(`stdoutObj`, `stderrObj`); when both name one object (a terminal), both streams are that object's
bytes. Only the calls of `linuxOutputCalls` append to an object (B2's write family and `ioctl`). External
kills: the OOM killer's SIGKILL (mm/oom_kill.c `__oom_kill_process`), SIGXCPU and SIGXFSZ from
RLIMIT_CPU (kernel/time/posix-cpu-timers.c `check_process_timers`) and RLIMIT_FSIZE
(mm/filemap.c `generic_write_check_limits`); and a fatal signal that has arrived (`FatalPending`).

`exit_group(n)` (94, kernel/exit.c:1129) ends the process with status `n & 0xff`
(`do_group_exit((error_code & 0xff) << 8)`). `exit(n)` (93, :1085) ends the calling thread with the
same status; in v1 the caller is the last thread (ExecSingleThread, A-F12b), so the process exits.
At exit the kernel also processes the robust list and, when other users of the mm remain, writes
0 to `clear_child_tid` (kernel/fork.c `mm_release`, ledger F8): for the last thread no other thread
or mapping can observe those writes (v1 has no `MAP_SHARED`). A non-last thread's exit needs an
outcome the spine lacks (flagged to boss, D1592).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The calls that may change an object's output: append to it or, for truncate, ftruncate and
fallocate, change its content (arm64 numbers, scripts/syscall.tbl): io_submit 2 (aio writes),
ioctl 29 (on a terminal `TCXONC`
can send one byte, drivers/tty/tty_ioctl.c:963-969, D4701), truncate 45 (by path), ftruncate 46 (truncates a file object: its observable content changes),
fallocate 47 (punch, zero, extend), write 64, writev 66, pwrite64 68, pwritev 70, sendfile 71, vmsplice 75, splice 76, tee 77,
sendto 206, sendmsg 211, sendmmsg 269, copy_file_range 285, pwritev2 287, io_uring_enter 426.
open_by_handle_at 265 and openat2 437 (`O_TRUNC` empties the file), process_madvise 440 (`MADV_REMOVE` makes a hole).
Not in the list: openat 56 and madvise 233, which can do the same. Their rules keep the output. -/
def linuxOutputCalls : List Nat := [2, 29, 45, 46, 47, 64, 66, 68, 70, 71, 75, 76, 77, 206, 211, 265, 269, 285, 287, 426, 437, 440]

/-- SIGKILL 9, SIGXCPU 24, SIGXFSZ 25 (include/uapi/asm-generic/signal.h). -/
def externalKillSigs : List Nat := [9, 24, 25]

/-- Signal `n` is pending, some thread that can take it doesn't block it, its action is the default, and the default
ends the process without a core dump. Linux often ends the whole process as soon as the signal is sent
(kernel/signal.c:963-1033, `complete_signal`), and then no later call can stop that, for example by blocking the signal.
If the thread isn't running and has another signal pending (`wants_signal`, :947-961), this one waits. -/
def FatalPending (k : LinuxK) (n : Nat) : Prop :=
  1 ≤ n ∧ n ≤ 64 ∧ linuxDefault ⟨n⟩ = .terminate ∧ (k.sig.action n).handler = 0#64 ∧
    ∃ t ∈ k.threads, k.sig.blocked t &&& sigBit n = 0#64 ∧
      (k.sig.pending t ||| k.sig.sharedPending) &&& sigBit n ≠ 0#64

def linuxExits : ExitSpec LinuxK where
  externalKill := fun k sig => sig.num ∈ externalKillSigs ∨ FatalPending k sig.num
  stdout := fun k => k.written k.stdoutObj
  stderr := fun k => k.written k.stderrObj
  outputCalls := linuxOutputCalls

def nrExit : Nat := 93
def nrExitGroup : Nat := 94

/-- The exit status `n & 0xff`. -/
def exitStatus (args : Fin 6 → BitVec 64) : UInt8 := UInt8.ofNat (args 0).toNat

def exitGroupRow : CallRow LinuxK Nat := fun i r => r = .terminal (.exited (exitStatus i.args))

/-- v1: the caller is the last thread (A-F12b). -/
def exitRow : CallRow LinuxK Nat := fun i r => r = .terminal (.exited (exitStatus i.args))

end OSWitness.Linux
end
