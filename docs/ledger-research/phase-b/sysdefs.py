#!/usr/bin/env python3
"""Ledger lane (runtime-arch, D1589): for every syscall named in docs/syscall-census.tsv, cite its arm64 number
(include/uapi/asm-generic/unistd.h) and its entry point (SYSCALL_DEFINEn) in the pinned kernel source.
Usage: python3 sysdefs.py <census.tsv> <kernel src root> [installed unistd_64.h] > syscalls.tsv
On 7.0 arm64 generates asm/unistd_64.h from arch/arm64/tools/syscall_64.tbl (ABIs from arch/arm64/kernel/Makefile.syscalls),
so that table is the primary citation; asm-generic/unistd.h and the installed generated header are cross-checks.
Only arch/arm64 and the generic (non-arch) tree are searched, so another arch's definition is never cited."""
import os, re, sys
census, src = sys.argv[1], sys.argv[2]
names = sorted({l.split("\t")[0] for l in open(census).read().splitlines()[1:] if re.fullmatch(r"[a-z0-9_]+", l.split("\t")[0])})
uni = "include/uapi/asm-generic/unistd.h"
nr = {}
for i, l in enumerate(open(os.path.join(src, uni)).read().splitlines(), 1):
    m = re.match(r"#define __NR(?:3264)?_(\w+)\s+(\d+)", l)
    if m: nr.setdefault(m.group(1), (int(m.group(2)), f"{uni}:{i}"))
# 3264 aliases: fstat -> __NR3264_fstat; mmap -> __NR3264_mmap etc. Lines like #define __NR3264_mmap 222.
defs = {}
pat = re.compile(r"^(?:COMPAT_)?SYSCALL_DEFINE(\d)\((\w+)")
for top, dirs, files in os.walk(src):
    rel = os.path.relpath(top, src)
    parts = rel.split(os.sep)
    if parts[0] in ("Documentation", "tools", "samples", "scripts", "sound", "LICENSES", "usr", "certs"): dirs[:] = []; continue
    if parts[0] == "drivers" and rel not in ("drivers", "drivers/char"): dirs[:] = []; continue
    if parts[0] == "arch" and len(parts) > 1 and parts[1] != "arm64": dirs[:] = []; continue
    for f in files:
        if not f.endswith(".c"): continue
        p = os.path.join(top, f)
        try: lines = open(p, errors="replace").read().splitlines()
        except OSError: continue
        for i, l in enumerate(lines, 1):
            m = pat.match(l)
            if m and not l.startswith("COMPAT"):
                defs.setdefault(m.group(2), []).append(f"{os.path.relpath(p, src)}:{i}")
TBL = "arch/arm64/tools/syscall_64.tbl"
ABIS = {"common", "64", "renameat", "rlimit", "memfd_secret"}  # arch/arm64/kernel/Makefile.syscalls:4 syscall_abis_64 (+ common, 64)
tbl = {}
for i, l in enumerate(open(os.path.join(src, TBL)).read().splitlines(), 1):
    c = l.split()
    if len(c) >= 3 and c[0].isdigit() and c[1] in ABIS: tbl.setdefault(c[2], (int(c[0]), f"{TBL}:{i}", c[3] if len(c) > 3 else ""))
gen = {}
G = sys.argv[3] if len(sys.argv) > 3 else None
if G and os.path.exists(G):
    for l in open(G).read().splitlines():
        m = re.match(r"#define __NR_(\w+)\s+(\d+)", l)
        if m: gen[m.group(1)] = int(m.group(2))
alias = {"newfstatat": "newfstatat", "fstat": "newfstat", "pread64": "pread64", "pwrite64": "pwrite64", "prlimit64": "prlimit64", "mmap": "mmap"}
print("syscall\tnr_arm64\tnr_source\tentry_point(SYSCALL_DEFINE)\tarm64_table\tinstalled_unistd_64.h\tagree")
for n in names:
    k = nr.get({"newfstatat": "fstatat"}.get(n, n), ("?", "?"))
    ent = tbl.get(n, (0, "", ""))[2]  # the table's entry symbol is authoritative (uname -> sys_newuname)
    key = ent[4:] if ent.startswith("sys_") else alias.get(n, n)
    d = defs.get(key, [])
    t = tbl.get(n, ("?", "?", "")); gv = gen.get(n, "?")
    agree = "yes" if str(k[0]) == str(t[0]) == str(gv) else "NO"
    print(f"{n}\t{k[0]}\t[src 7.0.0-1019.19~24.04.2] {k[1]}\t" + ("; ".join(d) if d else "? (arch or macro-generated; see notes)") + f"\t{t[1]} ({t[0]}, {t[2] or '?'})\t{gv}\t{agree}")
