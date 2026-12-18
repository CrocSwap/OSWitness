#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""R1-THP, Linux instance: the host part (a) of premise row D-R1-THP (D2311 L1, note v5.10:
'(a) THP never'), in the NOPERF shape. At launch AND at exit: the selected value of
/sys/kernel/mm/transparent_hugepage/enabled is 'never', and every per-size mTHP control
hugepages-*/enabled selects 'never' or 'inherit' (a per-size 'always'/'madvise' enables that
size even under a global 'never'); the shmem/tmpfs/memfd THP control shmem_enabled selects 'never'
or 'deny' and every hugepages-*/shmem_enabled selects 'never' or 'inherit' (runtime-arch LOW-1: a
huge shmem mapping would escape the anon knob); unchanged between launch and exit. The row's (c) part (the
image disables THP for itself / makes no madvise) is not a host check.
TIER (Doug D2373): host 'THP never' is a root/host setting, so this entry serves
ELEVATED grades only; the base-grade route is R1-THP-PROC (PR_SET_THP_DISABLE).
ROOT TRUST (reviewer-2 LOW-1): the knob is read at launch and at exit; a transient change by
root between the two readings is invisible to them and is the row's root trust.
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed."""
import argparse, glob, json, os, re, sys

BASE = "sys/kernel/mm/transparent_hugepage"


def selected(root, rel):
    print(f"NODE /{rel}")
    t = open(os.path.join(root, rel)).read()
    m = re.findall(r"\[([a-z]+)\]", t)
    if len(m) != 1:
        raise ValueError(f"/{rel}: no single selected value in {t.strip()!r}")
    return m[0]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--phase", choices=("pre", "exit"), required=True)
    ap.add_argument("--state", required=True)
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    fail = False

    def cond(ok, what):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what}")

    seen = {}
    g = selected(root, f"{BASE}/enabled")
    seen["enabled"] = g
    cond(g == "never", f"transparent_hugepage/enabled = [{g}] (need [never])")
    print(f"NODE /{BASE}")
    for p in sorted(glob.glob(os.path.join(root, BASE, "hugepages-*kB", "enabled"))):
        rel = os.path.relpath(p, root)
        v = selected(root, rel)
        size = rel.split("/")[-2]
        seen[size] = v
        cond(v in ("never", "inherit"), f"{size}/enabled = [{v}] (need [never] or [inherit])")
    sh = selected(root, f"{BASE}/shmem_enabled")
    seen["shmem_enabled"] = sh
    cond(sh in ("never", "deny"), f"transparent_hugepage/shmem_enabled = [{sh}] (need [never] or [deny])")
    for p in sorted(glob.glob(os.path.join(root, BASE, "hugepages-*kB", "shmem_enabled"))):
        rel = os.path.relpath(p, root)
        v = selected(root, rel)
        size = rel.split("/")[-2]
        seen[f"{size}/shmem"] = v
        cond(v in ("never", "inherit"), f"{size}/shmem_enabled = [{v}] (need [never] or [inherit])")
    if a.phase == "pre":
        json.dump(seen, open(a.state, "w"))
        print(f"STATE {json.dumps(seen, sort_keys=True)} -> {a.state}")
    else:
        before = json.load(open(a.state))
        cond(before == seen, f"launch -> exit unchanged ({len(seen)} controls)")
    print(f"VERDICT {'FAIL' if fail else 'PASS'}")
    sys.exit(1 if fail else 0)


if __name__ == "__main__":
    try:
        main()
    except SystemExit:
        raise
    except Exception as e:  # fail closed
        print(f"ERROR {type(e).__name__}: {e}")
        print("VERDICT FAIL")
        sys.exit(1)
