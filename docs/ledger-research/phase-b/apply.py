#!/usr/bin/env python3
"""Ledger lane (runtime-arch, D1589). Move prepared draft rows into the ledger for the clauses that exist on
this checkout and have no row yet. Drafts: docs/ledger-research/phase-b/drafts/<family>.tsv (same 7-column
header as the ledger). A draft row for a clause that does not exist yet stays in the draft (it is not copied),
so drafts can be written before a lane lands. Rows that already exist in any Ledger/*.tsv are never touched.
Usage: python3 docs/ledger-research/phase-b/apply.py [--root DIR] [--dry] [--drafts DIR]
Drafts default to the drafts/ folder beside this script, so it can be run against another checkout."""
import argparse, importlib.util, os
ap = argparse.ArgumentParser(); ap.add_argument("--root", default="."); ap.add_argument("--dry", action="store_true")
ap.add_argument("--drafts", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "drafts"))
a = ap.parse_args(); root = os.path.abspath(a.root)
spec = importlib.util.spec_from_file_location("gates", os.path.join(root, "tools", "gates.py"))
g = importlib.util.module_from_spec(spec); spec.loader.exec_module(g)
clauses = {full for rel, _, decls in g.parse(root) if g.layer_of(rel) == "Linux"
           for kind, _, full, private, _ in decls if not private and kind in ("def", "abbrev", "instance", "opaque")}
ldir = os.path.join(root, "OSWitness", "Linux", "Ledger")
have = set()
for f in os.listdir(ldir):
    if f.endswith(".tsv"): have |= {l.split("\t")[0] for l in open(os.path.join(ldir, f)).read().splitlines()[1:]}
ddir = a.drafts
for f in sorted(os.listdir(ddir)) if os.path.isdir(ddir) else []:
    if not f.endswith(".tsv"): continue
    L = open(os.path.join(ddir, f)).read().splitlines(); hdr = L[0]
    take = [l for l in L[1:] if l.split("\t")[0] in clauses and l.split("\t")[0] not in have]
    wait = [l.split("\t")[0] for l in L[1:] if l.split("\t")[0] not in clauses]
    print(f"{f}: {len(take)} rows to add; {len(wait)} drafts wait for their clause")
    if not take or a.dry: continue
    out = os.path.join(ldir, f)
    cur = open(out).read().splitlines() if os.path.exists(out) else [hdr]
    if cur[0].split("\t")[:5] != hdr.split("\t")[:5]: raise SystemExit(f"{out}: header differs")
    open(out, "w").write("\n".join(cur + take) + "\n")
