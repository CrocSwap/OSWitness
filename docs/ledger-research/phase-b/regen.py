"""Replace constant rows (nr*, errnos) in a ledger TSV with value-checked versions from gennr/genconst output files."""
import sys
target, *srcs = sys.argv[1:]
new = {}
for s in srcs:
    for l in open(s).read().splitlines()[1:]: new[l.split("\t")[0]] = l
L = open(target).read().splitlines(); n = 0
for i, l in enumerate(L[1:], 1):
    k = l.split("\t")[0]
    if k in new: L[i] = new[k]; n += 1
open(target, "w").write("\n".join(L) + "\n"); print("replaced", n)
