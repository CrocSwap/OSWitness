#!/usr/bin/env python3
"""Ledger lane helper (runtime-arch, D1589). List the Linux clauses on a checkout that have no ledger row
(G-ledger would fail) and the rows that name no clause, with each clause's file:line and docstring.
Usage: python3 docs/ledger-research/phase-b/missing.py [--root DIR] [--all]
  --all also lists clauses that have a row, with the row's verdict (to spot rows a lane revised).
Uses tools/gates.py of the same checkout, so it agrees with G-ledger by construction."""
import argparse, importlib.util, os, re, sys

ap = argparse.ArgumentParser(); ap.add_argument("--root", default="."); ap.add_argument("--all", action="store_true")
a = ap.parse_args(); root = os.path.abspath(a.root)
spec = importlib.util.spec_from_file_location("gates", os.path.join(root, "tools", "gates.py"))
g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)
files = g.parse(root)
clauses = {}
for rel, _, decls in files:
    if g.layer_of(rel) != "Linux": continue
    for kind, name, full, private, _ in decls:
        if not private and kind in ("def", "abbrev", "instance", "opaque"): clauses[full] = (kind, name, rel)
for p in g.PREMISES: clauses.setdefault(p, ("premise", p.split(".")[-1], "?"))
rows = {}
ldir = os.path.join(root, "OSWitness", "Linux", "Ledger")
for f in sorted(os.listdir(ldir)):
    if f.endswith(".tsv"):
        for n, line in enumerate(open(os.path.join(ldir, f), encoding="utf-8").read().splitlines()[1:], 2):
            c = line.split("\t"); rows[c[0]] = (f, n, c[4] if len(c) > 4 else "?")

def locate(rel, name):
    """file:line of the declaration and its docstring (first 200 chars)."""
    if rel == "?": return "?", ""
    src = open(os.path.join(root, rel), encoding="utf-8").read().splitlines()
    pat = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:\w+\s+)*(?:def|abbrev|instance|opaque|theorem|structure)\s+" + re.escape(name) + r"\b")
    for i, l in enumerate(src):
        if pat.match(l.strip()):
            j, doc = i - 1, []
            if j >= 0 and src[j].rstrip().endswith("-/"):
                while j >= 0:
                    doc.insert(0, src[j].strip())
                    if src[j].lstrip().startswith("/--"): break
                    j -= 1
            return f"{rel}:{i+1}", " ".join(doc)[:200]
    return rel, ""

miss = sorted(set(clauses) - set(rows)); stale = sorted(set(rows) - set(clauses))
print(f"# {len(clauses)} clauses, {len(rows)} rows: {len(miss)} without a row, {len(stale)} rows naming no clause")
for c in miss:
    loc, doc = locate(clauses[c][2], clauses[c][1]); print(f"MISSING\t{c}\t{loc}\t{doc}")
for r in stale: print(f"STALE\t{r}\tLedger/{rows[r][0]}:{rows[r][1]}")
if a.all:
    for c in sorted(set(clauses) & set(rows)):
        loc, _ = locate(clauses[c][2], clauses[c][1]); print(f"ROW\t{c}\t{loc}\tLedger/{rows[c][0]}:{rows[c][1]}\t{rows[c][2]}")
sys.exit(1 if miss or stale else 0)
