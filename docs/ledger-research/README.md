# Ledger research (D1558, runtime-arch-790c)

Scope: evidence for `OSWitness/Linux/Ledger/*.tsv` rows and a Phase B research inventory per clause family. Kernel pin
`7.0.0-1019-nvidia` (GB10). **Kernel source (D1559):** Ubuntu linux-nvidia-7.0 7.0.0-1019.19~24.04.2, read-only at GB10
`~/fleet/src/linux-nvidia-7.0.0-1019/src`. Paths in the ledger are relative to `src/`. The ledger's mechanism
cells are source-verified (file:line) as of commit `ledger: source-verified mechanisms`. The family notes under
`families/` still carry (inferred) markers where they were written from headers only; those are being converted.

Evidence labels used here:
- **header**: read in `/usr/src/linux-headers-7.0.0-1019-nvidia` (file named);
- **measured**: a program under `measure/`, run on GB10 for under 3 min; output in `measure/*.out`;
- **(inferred)**: kernel-source function names and behaviour taken from upstream Linux knowledge and NOT checked
  against 7.0.0-1019 source. Every `file:function` mechanism is (inferred) until the source is available.

Files:
- `rows.tsv`: one line per ledger row. Columns: the evidence checked, a justification, a **proposed** verdict
  (burn-3 decides), and findings. The ledger's 5-column header has no justification column, and `gates.py` checks
  that header. The justification therefore lives here; see question Q1 in `FINDINGS.md`.
- `FINDINGS.md`: clause-level problems found by measurement, and questions for boss/Doug.
- `families/C0.md` … `families/C8.md`: the Phase B inventory (mechanism plus the exact semantics a row must state).
- `calls.md`: the 31 startup calls plus the signer steady/exit calls and the E2 calls, with mechanism and semantics.
- `measure/`: `m1.c` (perms, errnos, auxv, rseq offsets), `m2.c` (write fault-in), `m3.c` (MRS, sigframe, forced
  fault, madvise). Build with `gcc -O0 -w -o mN.bin mN.c`.
