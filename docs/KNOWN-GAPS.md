# Known gaps

The [README](../README.md) has the short version. This page covers the details.

## Some of our rules don't match Linux yet

The lists in [`OSWitness/Linux/Ledger`](../OSWitness/Linux/Ledger) mark a rule `pending` while it is open. If we know
what is wrong, the lists or the comments in the Lean files say it in most cases, but not in all. A rule that is marked
`accepted` can be wrong, too. AI readers have compared nearly all of our rules with the source of Linux. We have
checked most of their reports, and most were right, at least in part. A few we have not checked yet. For many of the
right ones we have either repaired the rule, or the lists or the comments in the Lean files say what is not covered.
Known differences are, for example, that a failed call of `mmap` at a fixed address can still remove old pages, and
that on some cores two fields of the register FPCR read as 0 in a signal handler, where our rules keep the old values.

## Some common cases are not covered

Some common cases are not covered: memory that is mapped twice with `MAP_SHARED`, because a change at one address then
shows at the other, too; several threads, if one opens or closes descriptors or changes the arguments while another
one is in a call, or if they have different seccomp filters, or if one of them has got a descriptor table of its own
with `close_range`; a program that removes pages of its own stack, or a mapping that lies where the stack would grow,
because Linux then lets the stack grow there again and our rules don't; a program whose stack limit is raised by
another process; and a program started with `vfork`, `posix_spawn` or `system` that changes the memory mappings or
leaves a process behind that shares the memory. For 33 Linux calls, for example `ptrace`, `execve` and the calls of
io_uring, our rules don't say everything that Linux does. The model allows nearly any result of such a call. What else
the call does, at once or later, is missing. In our model a run may therefore end at such a call, and it is then
marked as not covered. Other calls have gaps in special cases that are not marked in this way, for example `ppoll` and
`epoll_pwait` with a signal mask. Other rules have been changed and wait for approval.
