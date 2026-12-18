#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""R1-COMPACT, Linux instance: the host part of premise row D-R1-COMPACT (D2311 L1, ported into the registry in
the NOPERF shape). vm.compact_unevictable_allowed = 0: compaction does not isolate or
migrate the deployment's mlocked (unevictable) pages, whichever path triggers it: kcompactd
(background and proactive, vm.compaction_proactiveness), direct compaction in the allocator, and
manual compaction (/proc/sys/vm/compact_memory, per-node compact). Other migration paths are other
entries' scope (runtime-arch LOW-2): memory offline and CMA are R1-HOTPLUG's, THP collapse
(khugepaged) is R1-THP's, NUMA migration is R1-NUMABAL's, KSM merging is R1-KSM's.
Checked at launch AND at exit (the knob must hold for the whole run); the exit phase also compares
with the launch reading.
ROOT TRUST (reviewer-2 LOW-1): the knob is read at launch and at exit; a transient change by
root between the two readings is invisible to them and is the row's root trust.
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed."""
import argparse, json, os, sys


def read(root, rel):
    print(f"NODE /{rel}")
    return open(os.path.join(root, rel)).read().strip()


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
    v = read(root, "proc/sys/vm/compact_unevictable_allowed")
    seen["compact_unevictable_allowed"] = v
    cond(v == "0", f"vm.compact_unevictable_allowed = {v} (need 0)")
    if a.phase == "pre":
        json.dump(seen, open(a.state, "w"))
        print(f"STATE {json.dumps(seen, sort_keys=True)} -> {a.state}")
    else:
        before = json.load(open(a.state))
        cond(before == seen, f"launch {json.dumps(before, sort_keys=True)} -> exit "
                             f"{json.dumps(seen, sort_keys=True)} (need unchanged)")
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
