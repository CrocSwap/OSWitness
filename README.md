# OSWitness

**A precise answer to the question: what can Linux do to my program while it's running?**

A program never has the processor to itself. Linux can pause it between any two instructions, run something else, move
its memory to a different place, deliver a signal, and carry on as if nothing happened. Programs rely on "as if nothing
happened" all the time. It is rarely written down, and almost never in a form you can prove things with.

OSWitness writes it down. It is a contract between a program and the operating system, stated in
[Lean](https://lean-lang.org): what the kernel may change, what it must leave alone, and what state the program finds
when it resumes.

## Why you might care

A proof that code is correct usually assumes the code runs undisturbed from start to finish. On a real machine it
doesn't. OSWitness is what lets you drop that assumption.

It may be useful if you:

- **verify programs that run on Linux** and want your result to hold for the real, interrupted run;
- **handle secrets**, and need to know whether the system could swap them to disk, expose them to a debugger or leak
  them through a performance counter;
- **work on operating systems or sandboxes** and want an exact statement of what user programs are entitled to expect.

It is not a verified kernel. It doesn't prove that Linux keeps its side of the contract. It states that side exactly, so
you can see what you are relying on and check the parts that can be checked.

## What's in it

| | |
|---|---|
| **The contract** | Interrupts, page faults, signals, threads, system calls and program launch, written so that other systems could be described the same way |
| **Linux on Arm** | The main effects of common system calls, from `mmap` and `futex` to `read`. This is a selection, not a full description of Linux |
| **Rules for the machine** | About 30 conditions on how the computer is set up, such as "secrets are never swapped to disk", "no debugger can attach" or "Linux runs at EL2 in VHE host mode" |
| **Checks you can run** | Scripts that test most of those conditions on an actual machine |

The last two go together. A rule such as "the processor runs at a fixed speed" comes with a plain statement of what it
means and, where possible, a script that checks the machine in front of you. Some rules are also tied to a precise
version that proofs can use. For others, that link is still to be written.

## Try it

**One limitation first:** a full build currently works only on an NVIDIA GB10 (DGX Spark) running the kernel we pinned,
because it reads facts from the machine it runs on and accepts only that one setup. Making it portable is on our list. Anyone can read the contract
and the machine rules without building anything.

- Start with [`OSWitness/Contract`](OSWitness/Contract) for the contract itself.
- See [`deploy/library.tsv`](deploy/library.tsv) for the machine rules in plain English.

On a matching machine:

```sh
git clone https://github.com/CrocSwap/OSWitness.git
cd OSWitness
python3 -I tools/generate.py
lake build
```

[Building and checking](docs/BUILDING.md) covers requirements, build times and the test suite.

## What you still have to trust

- **Linux keeps the contract.** We studied a specific kernel and tested what we could, but this is evidence rather than
  proof.
- **Some of our rules don't match Linux yet.** The lists in [`OSWitness/Linux/Ledger`](OSWitness/Linux/Ledger) mark a
  rule `pending` while it is open. If we know what is wrong, the lists or the comments in the Lean files say it in most
  cases, but not in all. A rule that is marked `accepted` can be wrong, too. AI readers have compared nearly all of our
  rules with the source of Linux. We have checked most of their reports, and most were right, at least in part. A few we
  have not checked yet. For many of the right ones we have either repaired the rule, or the lists or the comments in the
  Lean files say what is not covered. Known differences are, for example, that a failed call of `mmap` at a fixed
  address can still remove old pages, and that on some cores two fields of the register FPCR read as 0 in a signal
  handler, where our rules keep the old values. Some
  common cases are not covered: memory that is mapped twice with `MAP_SHARED`, because a change at one address then
  shows at the other, too; several threads, if one opens or closes descriptors or changes the arguments while another
  one is in a call, or if they have different seccomp filters; and a program started with `vfork`, `posix_spawn` or
  `system` that changes the memory mappings or leaves a process behind that shares the memory. For 51
  Linux calls, for example `setitimer`, `execve` and the calls of io_uring, our rules don't say everything that Linux
  does. The model allows nearly any result of such a call. What else the call does, at once or later, is missing. In
  our model a run may therefore end at such a call, and it is then marked as not covered. Other calls have gaps in
  special cases that are not marked in this way, for example `ppoll` and `epoll_pwait` with a signal mask. Other rules
  have been changed and wait for approval.
- **The machine stays as configured.** Many checks look at the start and end of a run. They can't prove that nothing
  changed in between.
- **Everything [IsaWitness](https://github.com/CrocSwap/IsaWitness) relies on**, since OSWitness is built on it.

## The bigger picture

OSWitness is the middle layer of three:

1. **[IsaWitness](https://github.com/CrocSwap/IsaWitness)** covers the processor: what each instruction does.
2. **OSWitness** covers the operating system: what Linux may do to a program while it runs.
3. **[CertiFFI](https://github.com/CrocSwap/CertiFFI)** covers the program: proofs that real compiled code does its job.

The [design notes](docs/DESIGN.md) explain how the contract is organized.

## License

Our code is under [Apache 2.0](LICENSE) except where a file states otherwise.
The kernel module [`gb10_read.c`](deploy/checks/FREQ-PIN/attestation/gb10_read.c) is licensed under GPL-2.0.

Linux is the registered trademark of Linus Torvalds in the U.S. and other countries. NVIDIA and
DGX Spark are trademarks of NVIDIA Corporation. OSWitness is an independent project.
