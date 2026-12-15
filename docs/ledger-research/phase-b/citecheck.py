#!/usr/bin/env python3
"""Ledger lane (runtime-arch, D1589). Check every kernel citation in the ledger against the pinned source.
For each `path:N` or `path:N-M` in a row's mechanism, and each bare `:N` that follows it (same file), the
identifiers written right after the citation (up to 3, e.g. `SYSCALL_DEFINE2(munmap)`, `-EINVAL`,
`find_vma_intersection`) must appear within 3 lines of the cited range. A cite whose file is missing, whose
line is past EOF, or whose identifiers are not found is reported as CHECK. OK lines are summarised per row.
Usage: python3 citecheck.py <ledger dir or tsv...> --src <kernel src> [--verbose]"""
import os, re, sys
args = [a for a in sys.argv[1:] if not a.startswith("--")]
src = sys.argv[sys.argv.index("--src") + 1]; args = [a for a in args if a != src]
verbose = "--verbose" in sys.argv
files = []
for a in args: files += [os.path.join(a, f) for f in sorted(os.listdir(a)) if f.endswith(".tsv")] if os.path.isdir(a) else [a]
PATH = re.compile(r"(?<![\w/.-])((?:(?:arch|mm|kernel|fs|include|drivers|net|lib|ipc|security|init|block)/[\w./-]+|[\w-]+)\.[chS]|arch/arm64/tools/sysreg):(\d+)(?:-(\d+))?")
BARE = re.compile(r"(?<![\w/.]):(\d+)(?:-(\d+))?")
IDENT = re.compile(r"-?[A-Za-z_][\w]*(?:\([\w, ]*\))?")
STOP = {"and", "or", "the", "to", "of", "in", "a", "on", "is", "for", "via", "then", "returns", "return", "sets", "calls", "no", "only", "with", "by",
        "if", "per", "from", "not", "when", "which", "src", "inferred", "see", "also", "each", "else", "it", "this", "that", "as", "at", "set", "line", "lines"}
cache = {}
BASE = {}
def resolve(p):
    """A bare basename (cpufeature.c) resolves to the unique file of that name, preferring arch/arm64."""
    if "/" in p: return p
    if not BASE:
        for top, dirs, fs in os.walk(src):
            rel = os.path.relpath(top, src)
            if rel.split(os.sep)[0] in ("Documentation", "tools", "samples", "scripts") or (rel.startswith("arch" + os.sep) and not rel.startswith(os.path.join("arch", "arm64"))): dirs[:] = []; continue
            for f in fs: BASE.setdefault(f, []).append(os.path.join(rel, f))
    c = BASE.get(p, [])
    a64 = [x for x in c if x.startswith("arch/arm64")]
    return (a64 or c)[0] if len(a64) == 1 or len(c) == 1 else (p if not c else "AMBIGUOUS:" + p + "=" + ",".join(c[:3]))
def lines(p):
    if p not in cache:
        q = os.path.join(src, p); cache[p] = open(q, errors="replace").read().splitlines() if os.path.exists(q) else None
    return cache[p]
def idents(text):
    out = []
    for m in IDENT.finditer(text[:120]):
        w = m.group(0)
        if w.lower() in STOP or len(w.strip("-")) < 3: continue
        out.append(re.sub(r"\(.*", "", w).lstrip("-") if not w.startswith("-E") else w.lstrip("-"))
        if len(out) == 3: break
    return out
total = bad = 0
for f in files:
    L = open(f).read().splitlines()
    for n, row in enumerate(L[1:], 2):
        c = row.split("\t"); mech = c[2] if len(c) > 2 else ""
        cites = []; cur = None; pos = 0
        events = sorted([(m.start(), "P", m) for m in PATH.finditer(mech)] + [(m.start(), "B", m) for m in BARE.finditer(mech)], key=lambda x: x[0])
        for start, kind, m in events:
            if kind == "P": cur = m.group(1); a, b = int(m.group(2)), int(m.group(3) or m.group(2)); after = mech[m.end():]
            elif cur and not any(s <= start < e for s, e in [(x.start(), x.end()) for x in PATH.finditer(mech)]):
                a, b = int(m.group(1)), int(m.group(2) or m.group(1)); after = mech[m.end():]
            else: continue
            cites.append((cur, a, b, idents(re.split(r"[;)]|\s->\s", after, 1)[0] if after else "")))
        for p, a, b, ids in cites:
            total += 1; p = resolve(p); src_l = lines(p) if not p.startswith("AMBIGUOUS") else None
            if src_l is None: bad += 1; print(f"CHECK {os.path.basename(f)}:{n} {c[0]}: {p} does not exist"); continue
            if b > len(src_l): bad += 1; print(f"CHECK {os.path.basename(f)}:{n} {c[0]}: {p}:{a} past EOF ({len(src_l)})"); continue
            win = "\n".join(src_l[max(0, a - 4):min(len(src_l), b + 3)])
            miss = [i for i in ids if i not in win]
            if ids and len(miss) == len(ids):
                bad += 1; print(f"CHECK {os.path.basename(f)}:{n} {c[0]}: {p}:{a}{'-'+str(b) if b!=a else ''} lacks {ids}; line reads: {src_l[a-1].strip()[:90]}")
            elif verbose: print(f"ok    {os.path.basename(f)}:{n} {p}:{a} {ids}")
print(f"# {total} citations, {bad} to check")
