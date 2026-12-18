#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""R1-HOTPLUG, Linux instance: the measurable part of premise row D-R1-HOTPLUG (D2311 L2, NOPERF
shape). At launch AND at exit: every memory block under /sys/devices/system/memory is online, and
the set of online blocks is unchanged between launch and exit (an offline during the run, which
migrates even mlocked pages, shows as a block leaving the set); CmaTotal = 0 in /proc/meminfo, and
the kernel command line has no cma=, movablecore=, kernelcore= or memhp_ token (no CMA area, no
Movable zone a contiguous allocation could migrate from). The row's OPERATOR part (no one offlines
memory and onlines it again between the two checks) is not checkable.
Also outside this check (runtime-arch LOW-1), operator/hardware trust like re-onlining
between the two checks: soft-offline (/sys/devices/system/memory/soft_offline_page,
root) and memory-failure/hwpoison migration (RAS).
ROOT TRUST (reviewer-2 LOW-1): the knob is read at launch and at exit; a transient change by
root between the two readings is invisible to them and is the row's root trust.
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed (also a kernel
without memory hotplug or without a CmaTotal line: no named exception without a ruling)."""
import argparse, json, os, sys

TOKENS = ("cma=", "movablecore=", "kernelcore=", "memhp_")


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
    mem = os.path.join(root, "sys/devices/system/memory")
    print("NODE /sys/devices/system/memory")
    if os.path.isdir(mem):
        blocks = sorted((b for b in os.listdir(mem) if b.startswith("memory") and b[6:].isdigit()),
                        key=lambda b: int(b[6:]))
        cond(len(blocks) > 0, f"{len(blocks)} memory blocks (need >= 1)")
        off = [b for b in blocks if read(root, f"sys/devices/system/memory/{b}/state") != "online"]
        cond(not off, f"blocks not online: {off[:8]}{' ...' if len(off) > 8 else ''} (need none)")
        seen["online"] = [b for b in blocks if b not in off]
    else:
        seen["online"] = []
        cond(False, "/sys/devices/system/memory absent (fail closed)")
    cma = [l for l in read(root, "proc/meminfo").splitlines() if l.startswith("CmaTotal:")]
    kb = int(cma[0].split()[1]) if cma else -1
    cond(kb == 0, f"CmaTotal = {kb if cma else 'no line'} kB (need 0; fail closed without the line)")
    seen["cma_kb"] = kb
    toks = [t for t in read(root, "proc/cmdline").split() if t.startswith(TOKENS)]
    cond(not toks, f"cmdline tokens {toks} (need none of {', '.join(TOKENS)})")
    if a.phase == "pre":
        json.dump(seen, open(a.state, "w"))
        print(f"STATE {len(seen['online'])} online blocks, cma {kb} kB -> {a.state}")
    else:
        before = json.load(open(a.state))
        gone = sorted(set(before["online"]) - set(seen["online"]), key=lambda b: int(b[6:]))
        cond(before == seen, f"launch -> exit unchanged (blocks gone: {gone[:8]}; cma "
                             f"{before['cma_kb']} -> {seen['cma_kb']} kB)")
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
