#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for FREQ-PIN/linux.py: a fake two-policy root (policy0: cpu0 nominal 2808 MHz; policy1: cpu1
nominal 3900 MHz), pinned at nominal; each plant changes one control. Prints
'PLANT <name> <expected> <rc> VERDICT <v>' per plant."""
import os, shutil, subprocess, sys, tempfile

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
CPU = "sys/devices/system/cpu"


def base():
    f = {CPU + "/cpufreq/boost": "0"}
    for i, nom in ((0, 2808), (1, 3900)):
        p = f"{CPU}/cpufreq/policy{i}/"
        f.update({p + "related_cpus": str(i), p + "scaling_governor": "performance",
                  p + "scaling_min_freq": str(nom * 1000), p + "scaling_max_freq": str(nom * 1000),
                  p + "boost": "0", p + "auto_select": "0", p + "perf_limited": "0",
                  p + "scaling_setspeed": "<unsupported>", f"{CPU}/cpu{i}/acpi_cppc/nominal_freq": str(nom)})
    return f


def plant(name, expect, change=None, drop=(), args=()):
    d = tempfile.mkdtemp(prefix="rta-fp-")
    try:
        f = {k: v for k, v in base().items() if k not in drop}
        f.update(change or {})
        for rel, txt in f.items():
            os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
            open(os.path.join(d, rel), "w").write(txt + "\n")
        r = subprocess.run([sys.executable, "-I", CHECK, "--root", d, *args], capture_output=True, text=True, timeout=60)
        v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
        print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
        if os.environ.get("PLANT_VERBOSE"):
            print(r.stdout + r.stderr)
    finally:
        shutil.rmtree(d)


P0 = CPU + "/cpufreq/policy0/"
plant("pinned-at-nominal", "PASS")
plant("pinned-at-nominal-exit", "PASS", args=("--phase", "exit"))
plant("placement-subset", "PASS", {CPU + "/cpufreq/policy1/scaling_min_freq": "1378000"}, args=("--cpus", str(0)))
plant("userspace-at-nominal", "PASS", {P0 + "scaling_governor": "userspace", P0 + "scaling_setspeed": "2808000"})
plant("min-below-max", "FAIL", {P0 + "scaling_min_freq": "338000"})
plant("pinned-at-max-not-nominal", "FAIL", {CPU + "/cpu0/acpi_cppc/nominal_freq": "2000"})
plant("governor-schedutil", "FAIL", {P0 + "scaling_governor": "schedutil"})
plant("userspace-off-nominal", "FAIL", {P0 + "scaling_governor": "userspace", P0 + "scaling_setspeed": "2000000"})
plant("policy-boost-on", "FAIL", {P0 + "boost": "1"})
plant("global-boost-on", "FAIL", {CPU + "/cpufreq/boost": "1"})
plant("cppc-autonomous", "FAIL", {P0 + "auto_select": "1"})
plant("stale-throttle-flag-pre", "FAIL", {P0 + "perf_limited": "1"})
plant("throttled-during-run", "INVALID", {P0 + "perf_limited": "2"}, args=("--phase", "exit"))
plant("unpinned-and-throttled-exit", "FAIL", {P0 + "perf_limited": "1", P0 + "boost": "1"}, args=("--phase", "exit"))
plant("nominal-unknown", "FAIL", drop=(CPU + "/cpu0/acpi_cppc/nominal_freq",))
plant("placement-cpu-without-policy", "FAIL", args=("--cpus", str(0) + "-2"))
plant("no-cpufreq", "FAIL", drop=tuple(k for k in base() if "/cpufreq/" in k))
