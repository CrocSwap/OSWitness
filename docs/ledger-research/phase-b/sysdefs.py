#!/usr/bin/env python3
"""Ledger lane (runtime-arch, D1589): for every syscall named in docs/syscall-census.tsv, cite its arm64 number
(include/uapi/asm-generic/unistd.h) and its entry point (SYSCALL_DEFINEn) in the pinned kernel source.
Usage: python3 sysdefs.py <census.tsv> <kernel src root> > syscalls.tsv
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
alias = {"newfstatat": "newfstatat", "fstat": "newfstat", "pread64": "pread64", "pwrite64": "pwrite64", "prlimit64": "prlimit64", "mmap": "mmap"}
print("syscall\tnr_arm64\tnr_source\tentry_point(SYSCALL_DEFINE)")
for n in names:
    k = nr.get({"newfstatat": "fstatat"}.get(n, n), ("?", "?"))
    d = defs.get(alias.get(n, n), [])
    print(f"{n}\t{k[0]}\t[src 7.0.0-1019.19~24.04.2] {k[1]}\t" + ("; ".join(d) if d else "? (arch or macro-generated; see notes)"))
