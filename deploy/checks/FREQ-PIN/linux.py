#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""FREQ-PIN, Linux instance (Doug D2300/D2306; D2307: pinned at NOMINAL). Generic meaning: during a
run, the clock of every CPU the deployment may run on is fixed and independent of the run: a fixed
governor, no boost/turbo, no autonomous hardware selection, scaling_min = scaling_max = the CPU's
nominal frequency, and no throttle event. Grade CT-T. Residual (stated, not prevented): firmware or
thermal throttling below the OS floor; it is detected by perf_limited and the run is INVALID.
usage: python3 -I linux.py [--root /] [--cpus CPUSET] [--phase pre|exit]
  pre:  every pin condition holds and perf_limited = 0 (a stale throttle flag must be cleared first)
  exit: the same conditions still hold; perf_limited != 0 on any policy -> VERDICT INVALID (the run
        record is invalid, not a FAIL to retry silently; reviewer-2 LOW-2)
One line per condition, then 'VERDICT PASS' (rc 0), 'VERDICT FAIL' (rc 1) or 'VERDICT INVALID' (rc 1).
Any internal error or a missing control is 'VERDICT FAIL'."""
import argparse, glob, os, sys

CPU = "sys/devices/system/cpu"


def cpus(spec):
    out = set()
    for part in spec.split(","):
        a, _, b = part.partition("-")
        out |= set(range(int(a), int(b or a) + 1))
    return out


ROOT = "/"


def rd(p):
    print(f"NODE /{os.path.relpath(p, ROOT)}")
    return open(p).read().strip()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--cpus", help="the placement CPU set (default: every CPU with a cpufreq policy)")
    ap.add_argument("--phase", choices=("pre", "exit"), default="pre")
    ap.add_argument("--state", help="deploy-gate interface; unused (exit re-reads the controls)")
    a = ap.parse_args()
    global ROOT
    root = ROOT = os.path.abspath(a.root)
    base = os.path.join(root, CPU)
    fail, invalid, seen = False, False, set()

    def cond(ok, what, why):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what} {why}")

    gb = os.path.join(base, "cpufreq/boost")
    if os.path.exists(gb):
        cond(rd(gb) == "0", "global", f"boost = {rd(gb)} (need 0)")
    pols = sorted(glob.glob(os.path.join(base, "cpufreq/policy*")))
    want = cpus(a.cpus) if a.cpus else None
    for pd in pols:
        name = os.path.basename(pd)
        rel = cpus(rd(os.path.join(pd, "related_cpus")).replace(" ", ","))
        if want is not None and not rel & want:
            continue
        seen |= rel
        gov = rd(os.path.join(pd, "scaling_governor"))
        lo, hi = int(rd(os.path.join(pd, "scaling_min_freq"))), int(rd(os.path.join(pd, "scaling_max_freq")))
        noms = {int(rd(os.path.join(base, f"cpu{c}/acpi_cppc/nominal_freq"))) * 1000
                for c in rel if os.path.exists(os.path.join(base, f"cpu{c}/acpi_cppc/nominal_freq"))}
        if len(noms) != 1:
            cond(False, name, f"nominal frequency unknown or not unique over cpus {sorted(rel)}: {sorted(noms)}")
            continue
        nom = noms.pop()
        if gov == "userspace":
            ss = rd(os.path.join(pd, "scaling_setspeed"))
            cond(ss == str(nom), name, f"governor userspace, setspeed {ss} (need {nom})")
        else:
            cond(gov == "performance", name, f"governor {gov} (need performance or userspace)")
        cond(lo == hi == nom, name, f"scaling_min {lo} / scaling_max {hi} kHz (need both = nominal {nom})")
        for knob, need in (("boost", "0"), ("auto_select", "0")):
            p = os.path.join(pd, knob)
            if os.path.exists(p):
                cond(rd(p) == need, name, f"{knob} = {rd(p)} (need {need})")
        pl = os.path.join(pd, "perf_limited")
        if os.path.exists(pl):
            v = rd(pl)
            if a.phase == "exit" and v != "0":
                invalid = True
                print(f"INVALID {name} perf_limited = {v}: throttled during the run")
            else:
                cond(v == "0", name, f"perf_limited = {v} (need 0" + (", clear it before launch)" if v != "0" else ")"))
    if want is not None and want - seen:
        cond(False, "placement", f"cpus {sorted(want - seen)} have no cpufreq policy")
    if not pols:
        cond(False, "cpufreq", "no cpufreq policy: the clock is not controllable, cannot pin")
    v = "FAIL" if fail else "INVALID" if invalid else "PASS"
    print(f"VERDICT {v}")
    sys.exit(0 if v == "PASS" else 1)


if __name__ == "__main__":
    try:
        main()
    except SystemExit:
        raise
    except Exception as e:  # fail closed
        print(f"ERROR {type(e).__name__}: {e}")
        print("VERDICT FAIL")
        sys.exit(1)
