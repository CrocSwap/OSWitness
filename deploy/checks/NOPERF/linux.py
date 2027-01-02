#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""NOPERF, Linux instance: the mechanical part of premise row D-NOPERF (D2306 D-e: ported into the
registry). D-NOPERF's LAUNCH CHECK, at launch AND at exit, from the row: perf_event_paranoid >= 4,
and a harmless counter, tried without rights, is refused (hostlimits.py says why both); arm_spe_pmu module refcount 0; the arm_spe_pmu IRQ count in /proc/interrupts unchanged between
launch and exit. Plus perf_user_access = 0 (the row's evidence column). The row's OPERATOR TRUST part
(no root/CAP_PERFMON SPE or BRBE session; a short session between the two checks) is not checkable.
usage: python3 -I linux.py [--root /] --phase pre --state FILE      (writes the launch IRQ count)
       python3 -I linux.py [--root /] --phase exit --state FILE     (compares with it)
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed, except
that an unloaded arm_spe_pmu module (no SPE driver: no SPE session possible) passes the SPE items."""
import argparse, json, os, re, sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "tools"))
import hostlimits  # noqa: E402


def pre_517(root):
    """True iff <root>/proc/sys/kernel/osrelease names a kernel before 5.17 (no arm64 perf_user_access)."""
    try:
        m = re.match(r"(\d+)\.(\d+)", open(os.path.join(root, "proc/sys/kernel/osrelease")).read())
        return bool(m) and (int(m[1]), int(m[2])) < (5, 17)
    except OSError:
        return False


def spe_irqs(root):
    """Sum of the per-CPU columns of the arm_spe_pmu line(s): only the first <ncpu> fields after the
    colon (the header names the CPU columns); the controller, hwirq number and name are not counts."""
    print("NODE /proc/interrupts")
    lines = open(os.path.join(root, "proc/interrupts")).read().splitlines()
    ncpu = len(lines[0].split())
    tot, n = 0, 0
    for l in lines[1:]:
        if "arm_spe_pmu" in l:
            n += 1
            tot += sum(int(x) for x in l.split(":", 1)[1].split()[:ncpu])
    return tot if n else None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--phase", choices=("pre", "exit"), required=True)
    ap.add_argument("--state", required=True)
    ap.add_argument("--perf-trial", help="planted roots only (refused for --root /): the result of the trial, JSON")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    fail = False

    def cond(ok, what):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what}")

    def node(rel):
        print(f"NODE /{rel}")
        return os.path.join(root, rel)

    for ok, what in hostlimits.perf_refused(root, a.perf_trial):
        cond(ok, what)
    pua = os.path.join(root, "proc/sys/kernel/perf_user_access")
    if os.path.exists(pua):
        v = open(node("proc/sys/kernel/perf_user_access")).read().strip()
        cond(v == "0", f"perf_user_access = {v} (need 0)")
    else:  # reviewer-2 LOW-1: fail closed, except the named exception PRE-5.17
        cond(pre_517(root), "perf_user_access knob absent: allowed only on a kernel before 5.17 (named exception "
             "PRE-5.17: arm64 EL0 PMU access did not exist), else fail closed")
    mod = os.path.join(root, "sys/module/arm_spe_pmu")
    if os.path.isdir(mod):
        rc = open(node("sys/module/arm_spe_pmu/refcnt")).read().strip()
        cond(rc == "0", f"arm_spe_pmu refcnt = {rc} (need 0: no live SPE event)")
        irq = spe_irqs(root)
        cond(irq is not None, f"arm_spe_pmu IRQ line in /proc/interrupts: {irq if irq is not None else 'missing'}")
        if a.phase == "pre":
            json.dump({"spe_irqs": irq}, open(a.state, "w"))
            print(f"STATE spe_irqs {irq} -> {a.state}")
        else:
            before = json.load(open(a.state))["spe_irqs"]
            cond(before == irq, f"arm_spe_pmu IRQ count launch {before} -> exit {irq} (need unchanged)")
    else:
        print("PASS arm_spe_pmu not loaded (no SPE driver)")
        if a.phase == "pre":
            json.dump({"spe_irqs": None}, open(a.state, "w"))
        elif json.load(open(a.state))["spe_irqs"] is not None:
            cond(False, "arm_spe_pmu unloaded during the run")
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
