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
and urgent data to a socket of its own raises `SIGURG` (net/unix/af_unix.c:2364). `Arrived` covers
a signal chosen with `F_SETSIG`.
`setuid` and related calls can reset `dumpable` (kernel/cred.c:382-388). One thing is not covered:
`ppoll` with a signal mask can deliver a signal that was blocked before the call. Don't use its row in that case.

51 more calls have an effect, at once or later, that this row doesn't describe (`uncoveredCalls`, D4769). Their
row, `uncoveredRow`, allows everything that this row allows, and it also lets the record end at the call as
`Termination.notCovered`.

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
  ⟨1, "io_destroy", false⟩,
  ⟨3, "io_cancel", false⟩,
  ⟨4, "io_getevents", false⟩,
  ⟨5, "setxattr", false⟩,
  ⟨6, "lsetxattr", false⟩,
  ⟨7, "fsetxattr", false⟩,
  ⟨8, "getxattr", false⟩,
  ⟨9, "lgetxattr", false⟩,
  ⟨10, "fgetxattr", false⟩,
  ⟨11, "listxattr", false⟩,
  ⟨12, "llistxattr", false⟩,
  ⟨13, "flistxattr", false⟩,
  ⟨14, "removexattr", false⟩,
  ⟨15, "lremovexattr", false⟩,
  ⟨16, "fremovexattr", false⟩,
  ⟨24, "dup3", false⟩,
  ⟨26, "inotify_init1", false⟩,
  ⟨27, "inotify_add_watch", false⟩,
  ⟨28, "inotify_rm_watch", false⟩,
  ⟨30, "ioprio_set", false⟩,
  ⟨31, "ioprio_get", false⟩,
  ⟨32, "flock", false⟩,
  ⟨33, "mknodat", false⟩,
  ⟨34, "mkdirat", false⟩,
  ⟨35, "unlinkat", false⟩,
  ⟨36, "symlinkat", false⟩,
  ⟨37, "linkat", false⟩,
  ⟨38, "renameat", false⟩,
  ⟨39, "umount2", false⟩,
  ⟨40, "mount", false⟩,
  ⟨41, "pivot_root", false⟩,
  ⟨43, "statfs", false⟩,
  ⟨44, "fstatfs", false⟩,
  ⟨45, "truncate", true⟩,
  ⟨46, "ftruncate", true⟩,
  ⟨47, "fallocate", true⟩,
  ⟨49, "chdir", false⟩,
  ⟨50, "fchdir", false⟩,
  ⟨51, "chroot", false⟩,
  ⟨52, "fchmod", false⟩,
  ⟨53, "fchmodat", false⟩,
  ⟨54, "fchownat", false⟩,
  ⟨55, "fchown", false⟩,
  ⟨60, "quotactl", false⟩,
  ⟨65, "readv", false⟩,
  ⟨67, "pread64", false⟩,
  ⟨68, "pwrite64", true⟩,
  ⟨69, "preadv", false⟩,
  ⟨70, "pwritev", true⟩,
  ⟨71, "sendfile", true⟩,
  ⟨73, "ppoll", false⟩,
  ⟨76, "splice", true⟩,
  ⟨77, "tee", true⟩,
  ⟨81, "sync", false⟩,
  ⟨82, "fsync", false⟩,
  ⟨83, "fdatasync", false⟩,
  ⟨84, "sync_file_range", false⟩,
  ⟨85, "timerfd_create", false⟩,
  ⟨86, "timerfd_settime", false⟩,
  ⟨87, "timerfd_gettime", false⟩,
  ⟨88, "utimensat", false⟩,
  ⟨89, "acct", false⟩,
  ⟨90, "capget", false⟩,
  ⟨91, "capset", false⟩,
  ⟨100, "get_robust_list", false⟩,
  ⟨101, "nanosleep", false⟩,
  ⟨102, "getitimer", false⟩,
  ⟨104, "kexec_load", false⟩,
  ⟨108, "timer_gettime", false⟩,
  ⟨109, "timer_getoverrun", false⟩,
  ⟨112, "clock_settime", false⟩,
  ⟨116, "syslog", false⟩,
  ⟨118, "sched_setparam", false⟩,
  ⟨127, "sched_rr_get_interval", false⟩,
  ⟨136, "rt_sigpending", false⟩,
  ⟨140, "setpriority", false⟩,
  ⟨141, "getpriority", false⟩,
  ⟨144, "setgid", false⟩,
  ⟨146, "setuid", false⟩,
  ⟨147, "setresuid", false⟩,
  ⟨148, "getresuid", false⟩,
  ⟨149, "setresgid", false⟩,
  ⟨150, "getresgid", false⟩,
  ⟨153, "times", false⟩,
  ⟨154, "setpgid", false⟩,
  ⟨155, "getpgid", false⟩,
  ⟨156, "getsid", false⟩,
  ⟨157, "setsid", false⟩,
  ⟨158, "getgroups", false⟩,
  ⟨159, "setgroups", false⟩,
  ⟨161, "sethostname", false⟩,
  ⟨162, "setdomainname", false⟩,
  ⟨163, "getrlimit", false⟩,
  ⟨166, "umask", false⟩,
  ⟨169, "gettimeofday", false⟩,
  ⟨170, "settimeofday", false⟩,
  ⟨171, "adjtimex", false⟩,
  ⟨173, "getppid", false⟩,
  ⟨174, "getuid", false⟩,
  ⟨175, "geteuid", false⟩,
  ⟨176, "getgid", false⟩,
  ⟨177, "getegid", false⟩,
  ⟨180, "mq_open", false⟩,
  ⟨181, "mq_unlink", false⟩,
  ⟨182, "mq_timedsend", false⟩,
  ⟨183, "mq_timedreceive", false⟩,
  ⟨185, "mq_getsetattr", false⟩,
  ⟨186, "msgget", false⟩,
  ⟨187, "msgctl", false⟩,
  ⟨188, "msgrcv", false⟩,
  ⟨189, "msgsnd", false⟩,
  ⟨190, "semget", false⟩,
  ⟨191, "semctl", false⟩,
  ⟨192, "semtimedop", false⟩,
  ⟨193, "semop", false⟩,
  ⟨194, "shmget", false⟩,
  ⟨195, "shmctl", false⟩,
  ⟨197, "shmdt", false⟩,
  ⟨198, "socket", false⟩,
  ⟨199, "socketpair", false⟩,
  ⟨200, "bind", false⟩,
  ⟨201, "listen", false⟩,
  ⟨202, "accept", false⟩,
  ⟨203, "connect", false⟩,
  ⟨204, "getsockname", false⟩,
  ⟨205, "getpeername", false⟩,
  ⟨206, "sendto", true⟩,
  ⟨207, "recvfrom", false⟩,
  ⟨208, "setsockopt", false⟩,
  ⟨209, "getsockopt", false⟩,
  ⟨211, "sendmsg", true⟩,
  ⟨212, "recvmsg", false⟩,
  ⟨213, "readahead", false⟩,
  ⟨217, "add_key", false⟩,
  ⟨218, "request_key", false⟩,
  ⟨219, "keyctl", false⟩,
  ⟨223, "fadvise64", false⟩,
  ⟨224, "swapon", false⟩,
  ⟨225, "swapoff", false⟩,
  ⟨227, "msync", false⟩,
  ⟨228, "mlock", false⟩,
  ⟨232, "mincore", false⟩,
  ⟨234, "remap_file_pages", false⟩,
  ⟨235, "mbind", false⟩,
  ⟨236, "get_mempolicy", false⟩,
  ⟨237, "set_mempolicy", false⟩,
  ⟨238, "migrate_pages", false⟩,
  ⟨239, "move_pages", false⟩,
  ⟨242, "accept4", false⟩,
  ⟨243, "recvmmsg", false⟩,
  ⟨263, "fanotify_mark", false⟩,
  ⟨264, "name_to_handle_at", false⟩,
  ⟨265, "open_by_handle_at", false⟩,
  ⟨266, "clock_adjtime", false⟩,
  ⟨267, "syncfs", false⟩,
  ⟨269, "sendmmsg", true⟩,
  ⟨270, "process_vm_readv", false⟩,
  ⟨271, "process_vm_writev", false⟩,
  ⟨272, "kcmp", false⟩,
  ⟨275, "sched_getattr", false⟩,
  ⟨276, "renameat2", false⟩,
  ⟨279, "memfd_create", false⟩,
  ⟨285, "copy_file_range", true⟩,
  ⟨286, "preadv2", false⟩,
  ⟨287, "pwritev2", true⟩,
  ⟨288, "pkey_mprotect", false⟩,
  ⟨289, "pkey_alloc", false⟩,
  ⟨290, "pkey_free", false⟩,
  ⟨291, "statx", false⟩,
  ⟨294, "kexec_file_load", false⟩,
  ⟨428, "open_tree", false⟩,
  ⟨429, "move_mount", false⟩,
  ⟨430, "fsopen", false⟩,
  ⟨431, "fsconfig", false⟩,
  ⟨432, "fsmount", false⟩,
  ⟨433, "fspick", false⟩,
  ⟨434, "pidfd_open", false⟩,
  ⟨436, "close_range", false⟩,
  ⟨437, "openat2", false⟩,
  ⟨438, "pidfd_getfd", false⟩,
  ⟨439, "faccessat2", false⟩,
  ⟨440, "process_madvise", false⟩,
  ⟨442, "mount_setattr", false⟩,
  ⟨443, "quotactl_fd", false⟩,
  ⟨444, "landlock_create_ruleset", false⟩,
  ⟨445, "landlock_add_rule", false⟩,
  ⟨446, "landlock_restrict_self", false⟩,
  ⟨447, "memfd_secret", false⟩,
  ⟨448, "process_mrelease", false⟩,
  ⟨450, "set_mempolicy_home_node", false⟩,
  ⟨451, "cachestat", false⟩,
  ⟨452, "fchmodat2", false⟩,
  ⟨453, "map_shadow_stack", false⟩,
  ⟨457, "statmount", false⟩,
  ⟨458, "listmount", false⟩,
  ⟨459, "lsm_get_self_attr", false⟩,
  ⟨460, "lsm_set_self_attr", false⟩,
  ⟨461, "lsm_list_modules", false⟩,
  ⟨463, "setxattrat", false⟩,
  ⟨464, "getxattrat", false⟩,
  ⟨465, "listxattrat", false⟩,
  ⟨466, "removexattrat", false⟩,
  ⟨467, "open_tree_attr", false⟩,
  ⟨468, "file_getattr", false⟩,
  ⟨469, "file_setattr", false⟩,
  ⟨470, "listns", false⟩]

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

/-- Calls with an effect, at once or later, that `unmodelledRow` doesn't describe (D4769). Examples: a timer that sends
a signal later (`setitimer`), a new program (`execve`), work that Linux does after the call has returned (`io_submit`,
io_uring), and other limits (`setrlimit`). -/
def uncoveredCalls : List UnmodelledCall := [
  ⟨0, "io_setup", false⟩,
  ⟨2, "io_submit", true⟩,
  ⟨58, "vhangup", false⟩,
  ⟨72, "pselect6", false⟩,
  ⟨74, "signalfd4", false⟩,
  ⟨75, "vmsplice", true⟩,
  ⟨92, "personality", false⟩,
  ⟨97, "unshare", false⟩,
  ⟨103, "setitimer", false⟩,
  ⟨105, "init_module", false⟩,
  ⟨106, "delete_module", false⟩,
  ⟨107, "timer_create", false⟩,
  ⟨110, "timer_settime", false⟩,
  ⟨111, "timer_delete", false⟩,
  ⟨117, "ptrace", false⟩,
  ⟨133, "rt_sigsuspend", false⟩,
  ⟨137, "rt_sigtimedwait", false⟩,
  ⟨138, "rt_sigqueueinfo", false⟩,
  ⟨142, "reboot", false⟩,
  ⟨143, "setregid", false⟩,
  ⟨145, "setreuid", false⟩,
  ⟨151, "setfsuid", false⟩,
  ⟨152, "setfsgid", false⟩,
  ⟨164, "setrlimit", false⟩,
  ⟨184, "mq_notify", false⟩,
  ⟨196, "shmat", false⟩,
  ⟨221, "execve", false⟩,
  ⟨229, "munlock", false⟩,
  ⟨231, "munlockall", false⟩,
  ⟨240, "rt_tgsigqueueinfo", false⟩,
  ⟨241, "perf_event_open", false⟩,
  ⟨262, "fanotify_init", false⟩,
  ⟨268, "setns", false⟩,
  ⟨273, "finit_module", false⟩,
  ⟨274, "sched_setattr", false⟩,
  ⟨280, "bpf", false⟩,
  ⟨281, "execveat", false⟩,
  ⟨282, "userfaultfd", false⟩,
  ⟨283, "membarrier", false⟩,
  ⟨284, "mlock2", false⟩,
  ⟨292, "io_pgetevents", false⟩,
  ⟨424, "pidfd_send_signal", false⟩,
  ⟨425, "io_uring_setup", false⟩,
  ⟨426, "io_uring_enter", true⟩,
  ⟨427, "io_uring_register", false⟩,
  ⟨441, "epoll_pwait2", false⟩,
  ⟨449, "futex_waitv", false⟩,
  ⟨454, "futex_wake", false⟩,
  ⟨455, "futex_wait", false⟩,
  ⟨456, "futex_requeue", false⟩,
  ⟨462, "mseal", false⟩]

/-- `munlock`, `munlockall` and `mlock2`: afterwards not every page may be locked. -/
def unlockCalls : List Nat := [229, 231, 284]

/-- The row of a call in `uncoveredCalls`. Either everything that `unmodelledRow` allows happens (for `unlockCalls`,
`mlockedAll` may become false as well), or the record ends at the call as not covered. After the first case the
model goes on without the effects that the row doesn't describe: a claim about the time after such a call can be
false. `Standard.Covered` says that a program makes no such call. -/
def uncoveredRow (c : UnmodelledCall) : CallRow LinuxK Nat := fun i r =>
  unmodelledRow c.output i r ∨
  (c.nr ∈ unlockCalls ∧ ∃ e u', unmodelledRow c.output i (.done e u') ∧
    r = .done { e with k' := { e.k' with mlockedAll := false } } u') ∨
  r = .terminal .notCovered

end OSWitness.Linux
end
