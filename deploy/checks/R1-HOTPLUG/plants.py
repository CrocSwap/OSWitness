#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for R1-HOTPLUG/linux.py: a fake root shaped like GB10 (3 blocks online, CmaTotal 0, plain cmdline); each plant runs pre, applies a
change, runs exit, and states the exit verdict (or the pre verdict, for a pre-only plant). Prints
'PLANT <name> <expected> <rc> VERDICT <v>'."""
import os, shutil, subprocess, sys, tempfile

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
BASE = {"sys/devices/system/memory/memory0/state": "online\n",
        "sys/devices/system/memory/memory1/state": "online\n",
        "sys/devices/system/memory/memory10/state": "online\n",
        "sys/devices/system/memory/auto_online_blocks": "online\n",
        "proc/meminfo": "MemTotal:       131072 kB\nCmaTotal:              0 kB\n",
        "proc/cmdline": "BOOT_IMAGE=/vmlinuz root=UUID=x ro quiet splash\n"}
HUGE = "sys/kernel/mm/hugepages/hugepages-{}kB/{}"
BASE.update({HUGE.format(kb, f): "0\n" for kb in (2048, 32768, 1048576)
             for f in ("nr_hugepages", "nr_overcommit_hugepages", "surplus_hugepages")})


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
plant("no-hotplug-in-kernel", "FAIL", rmdir=("sys/devices/system/memory",), pre_only=True)
plant("block-offline-at-launch", "FAIL", pre={"sys/devices/system/memory/memory1/state": "offline\n"}, pre_only=True)
plant("block-offlined-during-run", "FAIL", during={"sys/devices/system/memory/memory10/state": "offline\n"})
plant("block-going-offline", "FAIL", during={"sys/devices/system/memory/memory0/state": "going-offline\n"})
plant("non-block-entries-ignored", "PASS", pre={"sys/devices/system/memory/block_size_bytes": "8000000\n"})
plant("cma-area", "FAIL", pre={"proc/meminfo": "MemTotal:       131072 kB\nCmaTotal:          65536 kB\n"}, pre_only=True)
plant("no-cma-line", "FAIL", pre={"proc/meminfo": "MemTotal:       131072 kB\n"}, pre_only=True)
plant("cmdline-cma", "FAIL", pre={"proc/cmdline": "root=x cma=64M\n"}, pre_only=True)
plant("cmdline-movablecore", "FAIL", pre={"proc/cmdline": "root=x movablecore=4G\n"}, pre_only=True)
plant("cmdline-similar-name-ok", "PASS", pre={"proc/cmdline": "root=x nocma_debug=1\n"})
plant("block-state-missing", "FAIL", pre={"sys/devices/system/memory/memory1/phys_index": "1\n"},
      drop=("sys/devices/system/memory/memory1/state",), pre_only=True)
GIG = {f: HUGE.format(1048576, f) for f in ("nr_hugepages", "nr_overcommit_hugepages", "surplus_hugepages")}
plant("1g-overcommit-at-launch", "FAIL", pre={GIG["nr_overcommit_hugepages"]: "4\n"}, pre_only=True)
plant("1g-overcommit-during-run", "FAIL", during={GIG["nr_overcommit_hugepages"]: "4\n"})
plant("1g-surplus-at-exit", "FAIL", during={GIG["surplus_hugepages"]: "1\n"})
plant("1g-pool-grown-during-run", "FAIL", during={GIG["nr_hugepages"]: "2\n"})
plant("1g-pool-from-before-unchanged", "PASS", pre={GIG["nr_hugepages"]: "2\n"})
for f in GIG:
    plant(f"1g-{f}-missing", "FAIL", drop=(GIG[f],), pre_only=True)
plant("no-size-above-4m", "FAIL", rmdir=tuple(f"sys/kernel/mm/hugepages/hugepages-{kb}kB" for kb in (32768, 1048576)), pre_only=True)
plant("no-hugetlb", "FAIL", rmdir=("sys/kernel/mm/hugepages",), pre_only=True)
plant("32m-overcommit", "FAIL", pre={HUGE.format(32768, "nr_overcommit_hugepages"): "4\n"}, pre_only=True)
plant("2m-overcommit-is-buddy", "PASS", pre={HUGE.format(2048, "nr_overcommit_hugepages"): "4\n"})
plant("meminfo-missing", "FAIL", drop=("proc/meminfo",), pre_only=True)
