# m15: v1 signer signal mask after the seal (D1759, J4)

Clause: `OSWitness.Linux.AllBlockableBlocked k tid := k.sig.blocked tid = ~~~unblockable`
(`OSWitness/Linux/V1Signals.lean`; `~~~unblockable = 0xfffffffffffbfeff`). Binary: 07fea54d
(`specs/programs/v1-signer/07fea54d/`). Ledger row: `provided.tsv` `OSWitness.Linux.AllBlockableBlocked`.

## Dynamic (m14 trace, N=10)

`m14/strace.tgz` `val/r-*.st`. Every run makes exactly these `rt_sigprocmask` calls:

```
     10 rt_sigprocmask(SIG_SETMASK, ~[KILL STOP], NULL, 8) = 0     # prepare_process (.preinit_array)
     10 rt_sigprocmask(SIG_SETMASK, PTR, NULL, 8) = 0              # v1_seal, before mlockall/NNP/seccomp
```

Run order (r-1): execve; rt_sigprocmask ~[KILL STOP] (line 35); THP_DISABLE; DUMPABLE 0;
SIGPIPE/sigaltstack/SIGSEGV/SIGBUS set-up; rt_sigprocmask SETMASK (line 56); NO_NEW_PRIVS; seccomp
(line 59). After seccomp, across all 10 runs, the only calls are 10 write and 10 exit_group.
`m14/seal.txt` (gdb at the seal): `SigBlk: fffffffffffbfeff`, `Threads: 1`, `Seccomp: 2`.

## Static (m13 cg.py, sound, on the 07fea54d ELF)

```
$ python3 docs/ledger-research/measure/m13/cg.py signer-07fea54d.elf    # sha256 07fea54d...badf
# signer-07fea54d.elf: 12224 functions, sound, 910 roots, 10287 reached by direct calls + code address-taking
reached?  rt_sigprocmask 0  sigprocmask 1  pthread_sigmask 1  __pthread_sigmask 0
          epoll_pwait 0  epoll_pwait2 0  epoll_wait 0  uv__io_poll 0  uv_run 0
          ppoll 0  pselect 0  sigsuspend 0  sigtimedwait 0  sigwait 0  __restore_rt 0
```

`sigprocmask` and `pthread_sigmask` are reachable (abort, pthread paths; census rows 59 and 154).
After the seal, any of them that runs hits seccomp `KILL_PROCESS` (nr 135 is not in the allow list),
so the run ends; it never continues with a smaller mask. `epoll_pwait` is the only allowed call that can change the mask:
`fs/eventpoll.c:2508` with a non-NULL arg4, which the filter does not check. It is not reached.
That gap is evidence, not proof, the same class as the mmap row.
