/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Common
public import OSWitness.Linux.Signals
/-!
# Implemented but unmodelled calls (lane B2, D1589; boss: never ENOSYS for an implemented call)

Linux 7.0.0-1019 implements every call listed here. Each gets the most
permissive row the frozen spine allows. It may complete with any return, write any user memory
(declared reads and writes are the whole address space) and edit any mapping inside its
`mapEdits`. It may change in `K` only the descriptors, the regions inside `mapEdits` (A-F1),
the stored bytes, `lazyFree`, `discards`, `dumpable`, for an output call `written`, and it may leave
`SIGPIPE` (13), `SIGTTIN` (21), `SIGTTOU` (22), `SIGURG` (23), `SIGXFSZ` (25) and `SIGIO` (29) pending for its thread and the process
(D4701). Every other part
of `K` is kept, including any field added later. It may also block, or restart after writing any
memory (`ppoll`/`pselect6` write the remaining timeout before `restart_block`; D1596 (6)).

A call can send its caller a signal: `sendto` to a closed peer raises `SIGPIPE` (measured on GB10),
and urgent data to a socket of its own raises `SIGURG` (net/unix/af_unix.c:2364). A signal chosen with
`F_SETSIG` is not covered.
`setuid` and related calls can reset `dumpable` (kernel/cred.c:382-388). One thing is not covered:
`ppoll` and `io_uring_enter` with a signal mask can deliver a signal that was blocked before the call.
Don't use these rows in that case.

`output = true` marks calls that can write to a descriptor (they belong in `outputCalls`).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

structure UnmodelledCall where
  nr : Nat
  name : String
  output : Bool

/-- Implemented calls with permissive effects under this kernel contract. -/
def unmodelledCalls : List UnmodelledCall := [
  ⟨24, "dup3", false⟩,
  ⟨26, "inotify_init1", false⟩,
  ⟨27, "inotify_add_watch", false⟩,
  ⟨28, "inotify_rm_watch", false⟩,
  ⟨32, "flock", false⟩,
  ⟨34, "mkdirat", false⟩,
  ⟨35, "unlinkat", false⟩,
  ⟨36, "symlinkat", false⟩,
  ⟨37, "linkat", false⟩,
  ⟨38, "renameat", false⟩,
  ⟨43, "statfs", false⟩,
  ⟨44, "fstatfs", false⟩,
  ⟨46, "ftruncate", true⟩,
  ⟨49, "chdir", false⟩,
  ⟨50, "fchdir", false⟩,
  ⟨52, "fchmod", false⟩,
  ⟨53, "fchmodat", false⟩,
  ⟨54, "fchownat", false⟩,
  ⟨55, "fchown", false⟩,
  ⟨65, "readv", false⟩,
  ⟨67, "pread64", false⟩,
  ⟨68, "pwrite64", true⟩,
  ⟨69, "preadv", false⟩,
  ⟨70, "pwritev", true⟩,
  ⟨71, "sendfile", true⟩,
  ⟨73, "ppoll", false⟩,
  ⟨82, "fsync", false⟩,
  ⟨83, "fdatasync", false⟩,
  ⟨88, "utimensat", false⟩,
  ⟨118, "sched_setparam", false⟩,
  ⟨140, "setpriority", false⟩,
  ⟨141, "getpriority", false⟩,
  ⟨144, "setgid", false⟩,
  ⟨146, "setuid", false⟩,
  ⟨147, "setresuid", false⟩,
  ⟨149, "setresgid", false⟩,
  ⟨154, "setpgid", false⟩,
  ⟨155, "getpgid", false⟩,
  ⟨157, "setsid", false⟩,
  ⟨158, "getgroups", false⟩,
  ⟨159, "setgroups", false⟩,
  ⟨169, "gettimeofday", false⟩,
  ⟨173, "getppid", false⟩,
  ⟨174, "getuid", false⟩,
  ⟨175, "geteuid", false⟩,
  ⟨176, "getgid", false⟩,
  ⟨177, "getegid", false⟩,
  ⟨198, "socket", false⟩,
  ⟨199, "socketpair", false⟩,
  ⟨200, "bind", false⟩,
  ⟨201, "listen", false⟩,
  ⟨203, "connect", false⟩,
  ⟨204, "getsockname", false⟩,
  ⟨205, "getpeername", false⟩,
  ⟨206, "sendto", true⟩,
  ⟨207, "recvfrom", false⟩,
  ⟨208, "setsockopt", false⟩,
  ⟨209, "getsockopt", false⟩,
  ⟨211, "sendmsg", true⟩,
  ⟨212, "recvmsg", false⟩,
  ⟨235, "mbind", false⟩,
  ⟨242, "accept4", false⟩,
  ⟨243, "recvmmsg", false⟩,
  ⟨269, "sendmmsg", true⟩,
  ⟨285, "copy_file_range", true⟩,
  ⟨291, "statx", false⟩,
  ⟨425, "io_uring_setup", false⟩,
  ⟨426, "io_uring_enter", true⟩,
  ⟨427, "io_uring_register", false⟩,
  ⟨436, "close_range", false⟩,
  ⟨439, "faccessat2", false⟩]

/-- The whole address space. -/
def allMemory : List Buffer := [⟨0, 2 ^ 64⟩]

def unmodelledReads (_args : Fin 6 → BitVec 64) : List Buffer := allMemory
def unmodelledWrites (_args : Fin 6 → BitVec 64) : List Buffer := allMemory

def unmodelledRow (output : Bool) : CallRow LinuxK Nat := fun i r =>
  (∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ space.RegionsConfined i.k e ∧
    ∃ fds written regions stored lazyFree discards dumpable mine shared,
      e.k' =
        { i.k with
          fds := fds
          written := written
          regions := regions
          stored := stored
          lazyFree := lazyFree
          discards := discards
          dumpable := dumpable
          sig := { i.k.sig with
            pending := fun t => if t = i.tid then i.k.sig.pending t ||| mine else i.k.sig.pending t
            sharedPending := i.k.sig.sharedPending ||| shared } } ∧
      (mine ||| shared) &&& ~~~(sigBit 13 ||| sigBit 21 ||| sigBit 22 ||| sigBit 23 ||| sigBit 25 |||
        sigBit 29) = 0#64 ∧
      (output = false → written = i.k.written)) ∨
  (∃ key, r = .block key) ∨ (∃ kind ws u', r = .restart kind ws u')

end OSWitness.Linux
end
