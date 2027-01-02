#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""HOST-READOUT-PRIV, Linux instance (Doug D2300/D2306; NOTE-v2 §3). Generic meaning: during a run, no
principal outside the trusted set T can read, through an OS or driver interface, a readout that varies
with execution: (a) frequency / performance level (incl. delivered/reference counters, average
frequency, throttle flags), (b) temperature (and fan speed, a thermal proxy), (c) power, energy,
current, voltage. Static capability values (nominal/max frequency, trip points, limits) are out.
NOT covered (sibling ACTIVITY-READOUT-PRIV): cpuidle/cpufreq statistics, /proc/stat, interrupts,
softirqs, /proc/PID/*; NOT covered (FREQ-PIN, CT-T): frequency inferred by self-timing.
usage: python3 -I linux.py [--root /] [--etc ROOT/etc] [--trusted 0[,uid...]]
One line per node: 'FAIL|PASS <class> <path> <reason>', 'ABSENT <class>' for a class with no node,
then 'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1). Any internal error is 'VERDICT FAIL' (rc 1)."""
import argparse, glob, os, re, sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))), "tools"))
import hostlimits  # noqa: E402
import readpriv  # noqa: E402

CPU = "sys/devices/system/cpu"
CLASSES = {
    "freq": [CPU + "/cpufreq/policy*/scaling_cur_freq", CPU + "/cpufreq/policy*/cpuinfo_cur_freq",
             CPU + "/cpufreq/policy*/cpuinfo_avg_freq", CPU + "/cpufreq/policy*/perf_limited",
             CPU + "/cpu*/acpi_cppc/feedback_ctrs", "sys/class/devfreq/*/cur_freq"],
    "temp": ["sys/class/thermal/thermal_zone*/temp", "sys/class/hwmon/hwmon*/temp*_input",
             "sys/class/hwmon/hwmon*/fan*_input"],
    "power": ["sys/class/hwmon/hwmon*/power*_input", "sys/class/hwmon/hwmon*/power*_average",
              "sys/class/hwmon/hwmon*/energy*_input", "sys/class/hwmon/hwmon*/curr*_input",
              "sys/class/hwmon/hwmon*/in*_input", "sys/class/powercap/*/energy_uj",
              "sys/class/powercap/*/*/energy_uj", "sys/class/power_supply/*/power_now"],
    "driver": ["dev/nvidia[0-9]*", "dev/nvidiactl"],
}
# every hwmon attribute that looks like a sensor reading must be in a class (fail closed otherwise)
SENSOR = re.compile(r"[a-z]+[0-9]*_(input|average|lowest|highest|input_highest|input_lowest)")
KNOWN = re.compile(r"(temp|fan|power|energy|curr|in)[0-9]*_.*")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--etc")
    ap.add_argument("--trusted", default="0")
    ap.add_argument("--phase", choices=("pre", "exit"), default="pre", help="deploy-gate interface; the same check in both phases")
    ap.add_argument("--state", help="deploy-gate interface; unused (no state between phases)")
    ap.add_argument("--fcap-override", help="plants only (refused for --root /): JSON {relpath: hex xattr}")
    ap.add_argument("--perf-trial", help="plants only (refused for --root /): the result of hostlimits' trial, JSON")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    T = {int(x) for x in a.trusted.split(",")}
    _, groups = readpriv.principals(a.etc or os.path.join(root, "etc"))
    fail = False

    def node(cls, p, why_ok="trusted only"):
        nonlocal fail
        print(f"NODE /{os.path.relpath(p, root)}")
        r = readpriv.exposed(p, T, groups)
        fail |= r is not None
        print(f"{'FAIL' if r else 'PASS'} {cls} /{os.path.relpath(p, root)} {r or why_ok}")

    for cls, pats in CLASSES.items():
        ps = sorted({p for pat in pats for p in glob.glob(os.path.join(root, pat))})
        for p in ps:
            node(cls, p)
        if not ps:
            print(f"ABSENT {cls}")
    # unknown hwmon sensor attributes: fail closed when exposed
    for p in sorted(glob.glob(os.path.join(root, "sys/class/hwmon/hwmon*/*"))):
        b = os.path.basename(p)
        if SENSOR.fullmatch(b) and not KNOWN.fullmatch(b) and os.path.isfile(p):
            r = readpriv.exposed(p, T, groups)
            fail |= r is not None
            print(f"{'FAIL' if r else 'PASS'} unknown /{os.path.relpath(p, root)} "
                  f"{('unclassified sensor attribute, ' + r) if r else 'unclassified but trusted only'}")
    # tracefs exposes power:cpu_frequency events; perf is D-NOPERF's, cross-checked here
    tr = os.path.join(root, "sys/kernel/tracing")
    if os.path.isdir(tr):
        node("tracing", tr)
    else:
        print("ABSENT tracing")
    pp = os.path.join(root, "proc/sys/kernel/perf_event_paranoid")
    if os.path.isfile(pp):
        for ok, what in hostlimits.perf_refused(root, a.perf_trial):
            fail |= not ok
            print(f"{'PASS' if ok else 'FAIL'} perf {what}")
    else:
        print("ABSENT perf")
    ci = os.path.join(root, "proc/cpuinfo")
    if os.path.isfile(ci):
        mhz = sum(1 for l in open(ci, errors="replace") if "mhz" in l.lower())
        r = readpriv.exposed(ci, T, groups) if mhz else None
        fail |= r is not None
        print(f"{'FAIL' if r else 'PASS'} freq /proc/cpuinfo {mhz} MHz lines" + (f", {r}" if r else ""))
    # grants that bypass node modes (reviewer-2 MED-2): root-equivalent groups/sudoers, file caps, process caps
    fo = None
    if a.fcap_override:
        if os.path.samefile(root, "/"):
            raise SystemExit("--fcap-override is for plants only")
        import json
        fo = json.load(open(a.fcap_override))
    for ok, kind, what, why in readpriv.grants(root, a.etc or os.path.join(root, "etc"), T, groups, fo):
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} grant:{kind} {what} {why}")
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
