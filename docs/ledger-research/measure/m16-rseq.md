# m16: rseq_cs on the v1 signer (J4; ledger row OSWitness.Linux.RseqCsCleared)

Binary 07fea54d (`~/fleet/sprint/rta-repin/relink-1.elf`). gdb script `m16-rseq/rseq.gdb`:
- it catches `rseq` (nr 293) and takes the area address from x0;
- it sets a hardware watchpoint on `area + 8` (`rseq_cs`, 8 bytes);
- it runs to exit, and also catches the seccomp call (277).

| run | registration | rseq_cs writes by EL0 code (watchpoint hits) | exit |
|---|---|---|---|
| 1 | `rseq(0xaaaaaaaab720, 32, …)` | 0 | normal |
| 2 | `rseq(0xaaaaaaaab720, 32, …)` | 0 | normal |

m14 strace (10/10 runs): `rseq(…, 0x20, 0, 0xd428bc00) = 0`, from glibc's default registration.

A user-mode hardware watchpoint does not see the kernel's own `put_user` stores, so this measures
only that the program never enters an rseq critical section. That the kernel writes only 0 is the
source part of the row.
