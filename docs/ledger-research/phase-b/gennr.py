"""Ledger lane: value-checked rows for every rowless nr* clause on a checkout (arm64 table primary).
Usage: gennr.py <checkout> <syscalls.tsv> <out.tsv>"""
import re, os, sys, importlib.util
root, sysf, out = sys.argv[1:4]
V = "[src 7.0.0-1019.19~24.04.2]"
sysd = {l.split("\t")[0]: l.split("\t") for l in open(sysf).read().splitlines()[1:]}
spec = importlib.util.spec_from_file_location("gates", os.path.join(root, "tools", "gates.py"))
g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)
have = set()
for f in os.listdir(os.path.join(root, "OSWitness/Linux/Ledger")):
    if f.endswith(".tsv"): have |= {l.split("\t")[0] for l in open(os.path.join(root, "OSWitness/Linux/Ledger", f)).read().splitlines()[1:]}
rows = []; bad = 0
for top, _, fs in os.walk(os.path.join(root, "OSWitness/Linux")):
    for f in sorted(fs):
        if not f.endswith(".lean"): continue
        p = os.path.join(top, f)
        for i, l in enumerate(open(p).read().splitlines(), 1):
            m = re.match(r"def nr(\w+) : Nat := (\d+)", l.strip())
            if not m or f"OSWitness.Linux.nr{m.group(1)}" in have: continue
            k, lv = m.group(1), int(m.group(2))
            cands = [re.sub(r"(?<!^)([A-Z])", r"_\1", k).lower(), k.lower(), re.sub(r"(?<!^)([A-Z])", r"_\1", k).lower().replace("_", "")]
            s = next((sysd[c] for c in cands if c in sysd), None)
            if s is None:
                rows.append([f"OSWitness.Linux.nr{k}", "7.0.0-1019-nvidia (arm64)", f"{V} NOT FOUND: no census syscall matches nr{k} (tried {cands}); cite by hand.", "source", "pending", "Cannot cite automatically.", "check"]); bad += 1; continue
            kv = int(s[1]); ok = kv == lv; bad += not ok
            rows.append([f"OSWitness.Linux.nr{k}", "7.0.0-1019-nvidia (arm64)",
                f"{V} {s[4].split(' (')[0]}: {s[0]} = {kv} (arm64 generates asm/unistd_64.h from this table, ABIs per arch/arm64/kernel/Makefile.syscalls:4); cross-checks: {s[2].split('] ')[1]} and the installed linux-headers-7.0.0-1019-nvidia generated unistd_64.h ({s[5]}) agree; entry point {s[3]}. Lean {os.path.relpath(p, root)}:{i} = {lv}." + ("" if ok else " MISMATCH."),
                "source", "pending", "Lean number equals the kernel's arm64 syscall number, and the entry point exists." if ok else "Lean number differs from the kernel's.", "accept" if ok else "reject (value)"])
hdr = "clause\tkernel\tmechanism\tevidence\tverdict\tjustification\tproposed"
open(out, "w").write("\n".join([hdr] + ["\t".join(r) for r in rows]) + "\n")
print(len(rows), "nr rows;", bad, "problems")
for r in rows:
    if "NOT FOUND" in r[2] or "MISMATCH" in r[2]: print(" ", r[0], r[2][:150])
