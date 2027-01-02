# Known gaps

The [README](../README.md) has the short version. This page covers the details.

## Some of our rules don't match Linux yet

The lists in [`OSWitness/Linux/Ledger`](../OSWitness/Linux/Ledger) mark a rule `pending` while it is open. If we know
what is wrong, the lists or the comments in the Lean files say it in most cases, but not in all. A rule that is marked
`accepted` can be wrong, too. AI readers have compared nearly all of our rules with the source of Linux. We have
checked most of their reports, and most were right, at least in part. A few we have not checked yet. For many of the
right ones we have either repaired the rule, or the lists or the comments in the Lean files say what is not covered.
Known differences are, for example, that a failed call of `mmap` at a fixed address can still remove old pages, and
that Linux can move a program to a core that drops four bits of the register FPSR, where our rules keep them.

## Three rules for the machine were wrong

Three of our rules for the machine in `deploy/hosts/gb10/premises.tsv` were marked `accepted` from 19 December 2026 on, but
claimed too much. They are corrected and `pending` until they are signed again.

- **Recording by other users (`D-NOPERF`).** We asked for `perf_event_paranoid` of at least 2. At 2 or 3 a user without
  special rights can still record programs of their own with the processor's profiling unit. It takes 4, and a kernel that
  obeys the 4, as Ubuntu's does. The original Linux doesn't. The check passed such computers.
- **Large pages (`D-R1-THP`).** The rule said that a program never gets any. That is only so if the program or its
  launcher has switched them off for it.
- **Locked memory (`D-SEALRES-OS`).** The rule said that a locked page never goes to swap. With large blocks of shared
  memory it can.

If you have used one of these rules or the checks `NOPERF`, `HOST-READOUT-PRIV`, `R1-THP` or `SEALRES-OS` on your own
computer, run the new checks again. No theorem changes: the theorems assume these conditions, and the rules and checks are our evidence that they are met.

## Several threads that use the same memory

Theorems about several threads that contain steps of Linux may not hold on a real processor, if several threads, or
Linux and another thread, use the same memory at the same time. Our rules treat each step of Linux as one step at one
moment, and a real processor doesn't guarantee that. This is not repaired yet.

## Some common cases are not covered

- **Shared memory.** Memory that is mapped twice with `MAP_SHARED`, because a change at one address then shows at the
  other, too. Also a file that is mapped with `MAP_PRIVATE` and written afterwards: a page that the program has not
  changed itself shows the new bytes.
- **Several threads,** if one opens or closes descriptors or changes the arguments while another one is in a call, or if
  they have different seccomp filters, or if one of them has got a descriptor table of its own with `close_range`.
- **The stack.** A program that calls `mremap` or `munmap` on pages of its own stack, or removes a mapping that lies
  where the stack would grow. Our record doesn't always know how far the stack has grown, and Linux lets the stack grow
  again, after `mremap` also at the new place. Also a program whose stack limit is raised by another process, and
  `mprotect` with `PROT_GROWSDOWN`: Linux then changes the stack from its lowest page on, also below the range that the
  call names.
- **Child processes.** A program started with `vfork`, `posix_spawn` or `system` that changes the memory mappings or
  the program break, makes another child with `CLONE_PARENT`, or leaves a process behind that shares the memory.
- **Calls that wait.** A call that does a part of its work before it waits, for example a long write to a pipe. Linux
  shows this part at once, our rules only at the end of the call. And if a signal interrupts `FUTEX_LOCK_PI`, Linux can
  leave the bit `FUTEX_WAITERS` in the word before it starts the call again. Our rules say that nothing was written.
- **`mremap` on memory that is marked as mergeable** (`MADV_MERGEABLE`). A signal can interrupt the call, and Linux
  starts it again. Our rule for `mremap` has no such restart.
- **Results that look like a restart.** If a signal waits when a call ends, Linux reads the low 32 bits of the result. If
  they are -512, -513, -514 or -516, it can start the call again, even if the call was complete. An address from `mmap` or
  `brk` or a place from `lseek` can look like that. In our rules the call is complete.
- **Addresses with a tag.** Linux ignores the top byte of an address, so a program reaches each page at 256 addresses. Our
  rules are meant for a record that holds each page at all of them, and no rule checks that. If you write such a record
  yourself with the plain addresses only, our rules leave out things that Linux does, for example every `mprotect` that
  succeeds.
- **Error numbers.** A few file systems and drivers give error numbers that our lists don't have, so a call such as `mmap`
  can fail with one. The same is true of `shutdown` on some sockets. For `openat`, `read`, `write`, `writev`, `lseek`,
  `fcntl`, `fstat`, `newfstatat`, `faccessat`, `readlinkat`, `getdents64`, `close` and `madvise` we allow every number
  from 1 to 4095, which is all that Linux has.
- **User namespaces.** In a new user namespace Linux shows other numbers for the user and group ids as soon as somebody
  writes the mapping. Our rules keep the numbers that the record has.
- **Output files.** `openat` with `O_TRUNC` empties an output file, and `madvise` with `MADV_REMOVE` makes a hole in it. An
  ordinary store into a shared mapping of the file changes it, too. In our rules the output stays as it was there. After an
  error from `write` or `writev` our rules say: for `EINTR` and `EAGAIN` the output is as before. For every other error it
  is as before, or bytes have been added: for `write` a first part of the buffer, for `writev` the rule doesn't say which
  bytes. Linux can do more. On FUSE and on some network file systems, bytes can be in the file after `EINTR` and `EAGAIN`,
  too. On FUSE there can also be more bytes in the file than the call reports. With `O_DIRECT` a later part can be there
  without an earlier one. And after an error Linux doesn't move the position in the file. If the program then writes
  again, but less, the rest of the first write can stand behind it, unless the file is open with `O_APPEND`.
- **Signal frames.** A program that changes the frame of a signal by hand, or returns from a signal with a frame that
  Linux refuses. Also a program that moves the mapping `[vdso]` with `mremap`: from a handler without `SA_RESTORER`
  Linux then returns through the new place, our rules through the old one.
- **Two types of cores.** On the GB10, only the Cortex-X925 keeps bits 28 to 31 of the register FPSR. When Linux moves a
  thread to a Cortex-A725, these bits become 0 and stay 0. Our rules and our Arm model keep them. Both also keep bit 13
  of FPCR, which neither type of core keeps. This matters only for a program that sets these bits itself. The fields LEN
  and STRIDE of FPCR, which only the Cortex-A725 keeps, are covered: in the model each read gives them as written or as 0.
- **A program that starts another one in its place** with `execve`. Our record ends there with the path, the arguments and
  the environment. It says nothing about the new program, and `Standard.Covered` doesn't exclude this call.
- **32 Linux calls,** for example `ptrace`, `execveat` and the calls of io_uring. Our rules don't say everything that Linux
  does there. The model allows nearly any result of such a call. What else the call does, at once or later, is missing.
  In our model a run may therefore end at such a call, and it is then marked as not covered. It may also go on without
  the missing effects. **A statement about the time after such a call can then be false on Linux.** `Standard.Covered` in
  [Covered.lean](../OSWitness/Standard/Covered.lean) is the statement that a program makes none of these calls. It
  belongs beside every claim about a program with system calls.

Other calls have gaps in special cases that are not marked in this way, for example `ppoll` and `epoll_pwait` with a
signal mask. Other rules have been changed and wait for approval.
