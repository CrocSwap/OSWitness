# Phase B ledger prep (runtime-arch, Ledger lane, D1589)

All source citations below are `[src 7.0.0-1019.19~24.04.2]` (gb10 `~/fleet/src/linux-nvidia-7.0.0-1019/src`).
They are prepared ahead of the lanes' clauses, so a row can be written as soon as a clause lands. burn-3 sets
the verdicts. Anything marked "(inferred)" has not been read line by line or measured.

## Tools
- `missing.py [--root DIR] [--all]`: lists the Linux clauses on a checkout that have no ledger row (G-ledger would
  fail), and the rows that name no clause, with each clause's file:line and docstring. It uses the checkout's own
  `tools/gates.py`, so it agrees with G-ledger.
- `sysdefs.py <census.tsv> <src>` writes `syscalls.tsv`: for every syscall in `docs/syscall-census.tsv` (137
  names), its arm64 number and `include/uapi/asm-generic/unistd.h:line`, and its `SYSCALL_DEFINEn` entry point.
  Only `arch/arm64`, the generic tree and `drivers/char` are searched, so no other arch's definition is cited.

## Flow
A lane with new or changed Linux defs sends runtime-arch its branch and sha. runtime-arch commits the rows on top
(verdict `pending`) and sends the sha back. The lane fast-forwards and lands with all 6 gates passing.
New rows go in one file per family: `space.tsv` (B1), `io.tsv` (B2), `faults.tsv` (B3), `signals.tsv` (B4),
`lifecycle.tsv` (B5). Rows that already exist in `calls.tsv` stay there and are revised in place.

## Per-lane evidence prepared

### B1 Space (C1): F4 and the rejected `mmapErrnos`/`mmapRow`
| Item | Source |
|---|---|
| mmap entry (arm64) | arch/arm64/kernel/sys.c:21 `SYSCALL_DEFINE6(mmap…)` -> mm/util.c:565 `vm_mmap_pgoff` |
| EINTR (killable mmap lock) | mm/util.c:579-580 `if (mmap_write_lock_killable(mm)) return -EINTR;` |
| EEXIST (MAP_FIXED_NOREPLACE) | mm/mmap.c:411-413 |
| MAP_FIXED_NOREPLACE implies MAP_FIXED | mm/mmap.c:362 |
| ETXTBSY | mm/mmap.c:453 (file-backed path; outside v1 anonymous demand: inferred) |
| measured | `measure/m1-m4`: EEXIST 17 on GB10; page size 4096; protPerms; MADV_DONTNEED zero-fill; MADV_FREE |
| F1 (write faults in the source page) | FINDINGS F1 (pagemap bit 63 0 -> 1). Affects frame rules over residency |

### B2 I/O and misc rows: F2, F3 and the rejected `writeErrnos`/`writeRow`
| Item | Source |
|---|---|
| write entry | fs/read_write.c:748 `SYSCALL_DEFINE3(write…)` |
| F2: /dev/null never reads the buffer | drivers/char/mem.c:421 `write_null` returns `count`; :432 `write_iter_null` |
| F3: EDESTADDRREQ | net/ipv4/udp.c:1340, net/ipv6/udp.c:1531 (unconnected UDP); measured 89 (`measure/m3`) |
| other entries | `syscalls.tsv` (read, openat, close, fstat=`fs/stat.c:546`, ioctl, getrandom=`drivers/char/random.c:1384`, clock_gettime=`kernel/time/posix-timers.c:1127`, uname, …) |

### B3 Faults, emulated registers, vDSO (C3, C5): F6, C3-1, C3-2
| Item | Source |
|---|---|
| fault entry | arch/arm64/kernel/entry-common.c:549 `el0_da` -> arch/arm64/mm/fault.c:928 `do_mem_abort` -> :556 `do_page_fault` |
| si_code by class | fault.c:681/724 SEGV_MAPERR (no VMA); :636/:643/:688 SEGV_ACCERR (permission); :652/:696 SEGV_PKUERR (POE; not on GB10: inferred) |
| signal raised | fault.c:482 `arm64_force_sig_fault(inf->sig, inf->code, far, …)` |
| MRS emulation | arch/arm64/kernel/cpufeature.c:4153 `try_emulate_mrs` -> :4140 `do_emulate_mrs` -> :4098 `emulate_id_reg`: MIDR (:4101) is the real value, MPIDR = `SYS_MPIDR_SAFE_VAL` (:4105), REVIDR = 0 (:4107). Measured: MPIDR 0x80000000 on every core (F6); MIDR A725 0x410fd871 / X925 0x410fd851 per CPU |
| vDSO/vvar mapping | arch/arm64/kernel/vdso.c:120 `vdso_install_vvar_mapping`, :129 `_install_special_mapping` (vDSO text) |
| time-page seqlock | kernel/time/vsyscall.c:77 `update_vsyscall`, :86 `vdso_write_begin` / :124 `vdso_write_end`; include/vdso/helpers.h:31-80 |

### B4 Signals (C4): F5, RestartKind
| Item | Source |
|---|---|
| delivery | arch/arm64/kernel/signal.c:1626 `arch_do_signal_or_restart` -> :1588 `handle_signal` -> :1537 `setup_rt_frame` |
| frame layout | signal.c:1172 `setup_sigframe_layout`; the SVE record is written by :1318-1320 -> :395 `preserve_sve_context` (:413 `SVE_MAGIC`). Measured on GB10: FPSIMD 528, ESR 16, SVE 16 (header only), terminator (F5) |
| rt_sigreturn | signal.c:1126 `SYSCALL_DEFINE0(rt_sigreturn)`; :1133 `restart_block.fn = do_no_restart_syscall`; parse of SVE_MAGIC :865 |
| restart kinds | signal.c:1651-1654 (ERESTARTNOHAND, ERESTARTSYS, ERESTARTNOINTR, ERESTART_RESTARTBLOCK) and :1672-1673 (handler-present restart rule); :1577-1582 `setup_restart_syscall` (x8 = `__NR_restart_syscall`) |
| sigaltstack | kernel/signal.c:4445 |
| rt_sigaction / rt_sigprocmask | `syscalls.tsv` |

### B5 Lifecycle (C6, C7, C8): F7, F8, auxv
| Item | Source |
|---|---|
| auxv (24 entries, order) | fs/binfmt_elf.c:165 `create_elf_tables`, :250-290 `NEW_AUX_ENT` (HWCAP … RSEQ_FEATURE_SIZE :289, RSEQ_ALIGN :290); measured order in FINDINGS (confirmations) |
| auxvDefault (absent types -> 0) | `measure/m5` (glibc 2.39 getauxval, static and dynamic): this is glibc, not kernel |
| exit / exit_group | kernel/exit.c:1085 / :1129; :897 `do_exit` |
| clone3 (creates a thread; ExecSingleThread excludes it) | kernel/fork.c:2943 |
| F7 futexCmd | include/uapi/linux/futex.h:28 `FUTEX_CMD_MASK`; kernel/futex/syscalls.c:116 `cmd = op & FUTEX_CMD_MASK` |
| F8 linuxSyncOf | kernel/fork.c:1478-1488 (clear_child_tid + FUTEX_WAKE); kernel/futex/core.c:1154 `exit_robust_list` |
| rseq | kernel/rseq.c:547; include/linux/rseq_entry.h:492-495, :341/:346 |
