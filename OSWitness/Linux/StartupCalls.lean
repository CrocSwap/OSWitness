/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
/-!
# The v1 startup call list (DESIGN C2, §13 A-F10): the 31 distinct calls the census observed (strace)
in the startup phase, with their arm64 numbers.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
set_option autoImplicit false

def startupCalls : List (String × Nat) :=
  [("brk", 214), ("clock_gettime", 113), ("clone3", 435), ("close", 57), ("epoll_create1", 20),
   ("eventfd2", 19), ("faccessat", 48), ("fstat", 80), ("futex", 98), ("getcpu", 168),
   ("getrandom", 278), ("gettid", 178), ("madvise", 233), ("mmap", 222), ("mprotect", 226),
   ("munmap", 215), ("openat", 56), ("pipe2", 59), ("prctl", 167), ("prlimit64", 261),
   ("read", 63), ("readlinkat", 78), ("rseq", 293), ("rt_sigaction", 134),
   ("rt_sigprocmask", 135), ("sched_yield", 124), ("set_robust_list", 99),
   ("set_tid_address", 96), ("sigaltstack", 132), ("sysinfo", 179), ("write", 64)]

end OSWitness.Linux
end
