#!/usr/bin/env python3
"""Ledger lane (runtime-arch, D1589). Draft rows for numeric constant clauses (errno and signal numbers): read the
Lean value of each `def NAME : Nat := N` / `def NAME : Signal := ⟨N⟩` in the Linux layer of a checkout, find
`#define NAME N` in the arm64 uapi headers of the pinned kernel source, and emit a ledger row. A value mismatch or
a missing define is emitted with verdict pending and the word MISMATCH/NOT FOUND, never hidden.
Usage: python3 genconst.py <checkout> <kernel src> <family.tsv> NAME... (writes/updates draft rows)"""
import os, re, sys
root, src, out, names = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
V = "[src 7.0.0-1019.19~24.04.2]"
HDRS = ["include/uapi/asm-generic/errno-base.h", "include/uapi/asm-generic/errno.h", "include/uapi/asm-generic/signal.h"]
defs = {}
for h in HDRS:
    for i, l in enumerate(open(os.path.join(src, h)).read().splitlines(), 1):
        m = re.match(r"#define\s+(\w+)\s+(\d+)\b", l)
        if m: defs.setdefault(m.group(1), (int(m.group(2)), f"{h}:{i}"))
lean = {}
for top, _, files in os.walk(os.path.join(root, "OSWitness", "Linux")):
    for f in files:
        if not f.endswith(".lean"): continue
        p = os.path.join(top, f)
        for i, l in enumerate(open(p).read().splitlines(), 1):
            m = re.match(r"def\s+(\w+)\s*:\s*(?:Nat|Signal)\s*:=\s*(?:⟨\s*)?(\d+)", l.strip())
            if m: lean[m.group(1)] = (int(m.group(2)), f"{os.path.relpath(p, root)}:{i}")
hdr = "clause\tkernel\tmechanism\tevidence\tverdict\tjustification\tproposed"
rows = {}
if os.path.exists(out):
    for l in open(out).read().splitlines()[1:]: rows[l.split("\t")[0]] = l
ARM64 = {'signal number': 'arm64: arch/arm64/include/uapi/asm/signal.h:26 includes asm-generic/signal.h and defines no signal number', 'errno value': 'arm64: errno.h is mandatory-y in include/uapi/asm-generic/Kbuild:10, so asm/errno.h wraps asm-generic/errno.h'}
for n in names:
    lv, ll = lean.get(n, (None, "?"))
    kv, kl = defs.get(n, (None, None))
    kind = "signal number" if n.startswith("SIG") else "errno value"
    if kv is None: mech, just, prop = f"NOT FOUND: no #define {n} in the arm64 uapi headers ({', '.join(HDRS)}).", "Cannot cite.", "reject (no source)"
    elif kv != lv: mech, just, prop = f"MISMATCH: Lean {n} = {lv} ({ll}); {V} {kl} #define {n} {kv}.", "Lean value differs from the kernel's.", "reject (value)"
    else: mech, just, prop = f"{V} {kl}: #define {n} {kv} ({ARM64[kind]}). Lean {ll} = {lv}.", f"Lean value equals the kernel's uapi {kind}.", "accept"
    rows[f"OSWitness.Linux.{n}"] = "\t".join([f"OSWitness.Linux.{n}", "7.0.0-1019-nvidia (arm64 uapi)", mech, "source", "pending", just, prop])
open(out, "w").write("\n".join([hdr] + [rows[k] for k in sorted(rows)]) + "\n")
print(out, len(rows), "rows;", sum("MISMATCH" in r or "NOT FOUND" in r for r in rows.values()), "problems")
