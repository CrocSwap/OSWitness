#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for R1-NUMABAL/linux.py: a fake root shaped like GB10 (numa_balancing 0, node0 only); each plant runs pre, applies a
change, runs exit, and states the exit verdict (or the pre verdict, for a pre-only plant). Prints
'PLANT <name> <expected> <rc> VERDICT <v>'."""
import os, shutil, subprocess, sys, tempfile

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
BASE = {"proc/sys/kernel/numa_balancing": "0\n",
        "sys/devices/system/node/node0/cpulist": "0-19\n", "sys/devices/system/node/possible": "0\n"}


def write(d, files):
    for rel, t in files.items():
        os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
        open(os.path.join(d, rel), "w").write(t)


def run(d, phase):
    return subprocess.run([sys.executable, "-I", CHECK, "--root", d, "--phase", phase, "--state",
                           os.path.join(d, "st.json")], capture_output=True, text=True, timeout=60)


def plant(name, expect, pre=None, during=None, drop=(), pre_only=False, rmdir=()):
    d = tempfile.mkdtemp(prefix="rta-r1-")
    try:
        write(d, {k: v for k, v in dict(BASE, **(pre or {})).items() if k not in drop})
        for r in rmdir:
            shutil.rmtree(os.path.join(d, r), ignore_errors=True)
        r = run(d, "pre")
        if not pre_only:
            write(d, during or {})
            r = run(d, "exit")
        v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
        print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
        if os.environ.get("PLANT_VERBOSE"):
            print(r.stdout + r.stderr)
    finally:
        shutil.rmtree(d)


plant("gb10-shape-quiet-run", "PASS")
plant("balancing-on-at-launch", "FAIL", pre={"proc/sys/kernel/numa_balancing": "1\n"}, pre_only=True)
plant("balancing-memory-tiering", "FAIL", pre={"proc/sys/kernel/numa_balancing": "2\n"}, pre_only=True)
plant("balancing-set-during-run", "FAIL", during={"proc/sys/kernel/numa_balancing": "1\n"})
plant("second-node-at-launch", "FAIL", pre={"sys/devices/system/node/node1/cpulist": "\n"}, pre_only=True)
plant("node-onlined-during-run", "FAIL", during={"sys/devices/system/node/node1/cpulist": "\n"})
plant("non-node-entries-ignored", "PASS", pre={"sys/devices/system/node/has_cpu": "0\n"})
plant("knob-missing", "FAIL", drop=("proc/sys/kernel/numa_balancing",), pre_only=True)
