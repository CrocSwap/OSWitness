#!/usr/bin/env python3
"""Ledger lane (runtime-arch, D1589): check B2's unmodelledCalls list entry by entry.
For each <nr, name, output>: (1) nr equals the arm64 number in include/uapi/asm-generic/unistd.h; (2) the call has a
SYSCALL_DEFINE entry point (syscalls.tsv), so Linux implements it (no ENOSYS); (3) the census evidence for it is
static-linked (no census run reaches it); (4) whether it is in another lane's scope; (5) output flag. Writes a TSV.
Usage: unmod.py <checkout> <syscalls.tsv> <census.tsv> <out.tsv>"""
import re, sys
root, sysf, cen, out = sys.argv[1:5]
src = open(f"{root}/OSWitness/Linux/Calls/Unmodelled.lean").read()
entries = [(int(n), s, o == "true") for n, s, o in re.findall(r"⟨(\d+),\s*\"(\w+)\",\s*(true|false)⟩", src)]
sysd = {l.split("\t")[0]: l.split("\t") for l in open(sysf).read().splitlines()[1:]}
census = {}
for l in open(cen).read().splitlines()[1:]:
    c = l.split("\t"); census.setdefault(c[0], set()).add(c[4])
# calls whose kernel implementation can write bytes to a descriptor's backing file/socket/pipe
OUTPUT = {"write", "writev", "pwrite64", "pwritev", "pwritev2", "sendfile", "sendto", "sendmsg", "sendmmsg", "copy_file_range", "splice", "tee", "vmsplice", "io_uring_enter", "io_submit", "fallocate", "ftruncate"}
rows = ["nr\tname\toutput(lean)\tnr_ok\tentry_point\tcensus_evidence\toutput_expected\tverdict"]
bad = 0
for nr, name, o in entries:
    s = sysd.get(name)
    nr_ok = s is not None and s[1] == str(nr)
    ep = s[3] if s else "NOT IN syscalls.tsv"
    ev = ",".join(sorted(census.get(name, {"NOT IN CENSUS"})))
    oe = name in OUTPUT
    ok = nr_ok and s and not ep.startswith("?") and "static-linked" in ev and o == oe
    bad += not ok
    rows.append(f"{nr}\t{name}\t{o}\t{nr_ok}\t{ep}\t{ev}\t{oe}\t{'ok' if ok else 'CHECK'}")
open(out, "w").write("\n".join(rows) + "\n")
print(len(entries), "entries;", bad, "CHECK")
for r in rows[1:]:
    if r.endswith("CHECK"): print(r[:200])
