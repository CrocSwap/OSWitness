#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for R1-THP/linux.py: a fake root shaped like GB10 (THP never; 64kB never, 2048kB inherit); each plant runs pre, applies a
change, runs exit, and states the exit verdict (or the pre verdict, for a pre-only plant). Prints
'PLANT <name> <expected> <rc> VERDICT <v>'."""
import os, shutil, subprocess, sys, tempfile

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
T = "sys/kernel/mm/transparent_hugepage"
NEV = "always madvise [never]\n"
BASE = {f"{T}/enabled": NEV, f"{T}/hugepages-64kB/enabled": "always inherit madvise [never]\n",
        f"{T}/hugepages-2048kB/enabled": "always [inherit] madvise never\n",
        f"{T}/shmem_enabled": "always within_size advise [never] deny force\n",
        f"{T}/hugepages-64kB/shmem_enabled": "always [inherit] within_size advise never\n",
        f"{T}/hugepages-2048kB/shmem_enabled": "always inherit within_size advise [never]\n",
        "proc/self/mounts": "tmpfs /dev/shm tmpfs rw,nosuid,nodev,inode64 0 0\n"}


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


plant("never-quiet-run", "PASS")
plant("gb10-today-madvise", "FAIL", pre={f"{T}/enabled": "always [madvise] never\n"}, pre_only=True)
plant("always", "FAIL", pre={f"{T}/enabled": "[always] madvise never\n"}, pre_only=True)
plant("per-size-always-under-never", "FAIL", pre={f"{T}/hugepages-64kB/enabled": "[always] inherit madvise never\n"},
      pre_only=True)
plant("per-size-madvise-under-never", "FAIL", pre={f"{T}/hugepages-2048kB/enabled": "always inherit [madvise] never\n"},
      pre_only=True)
plant("no-per-size-controls", "PASS", rmdir=(f"{T}/hugepages-64kB", f"{T}/hugepages-2048kB"))
plant("shmem-deny", "PASS", pre={f"{T}/shmem_enabled": "always within_size advise never [deny] force\n"})
plant("shmem-advise", "FAIL", pre={f"{T}/shmem_enabled": "always within_size [advise] never deny force\n"},
      pre_only=True)
plant("shmem-force", "FAIL", pre={f"{T}/shmem_enabled": "always within_size advise never deny [force]\n"},
      pre_only=True)
plant("per-size-shmem-always", "FAIL", pre={f"{T}/hugepages-64kB/shmem_enabled":
      "[always] inherit within_size advise never\n"}, pre_only=True)
plant("shmem-enabled-during-run", "FAIL", during={f"{T}/shmem_enabled": "always within_size [advise] never deny force\n"})
plant("tmpfs-mounted-huge", "FAIL", pre={"proc/self/mounts": "x /mnt/x tmpfs rw,huge=always 0 0\n"}, pre_only=True)
plant("mounts-missing", "FAIL", drop=("proc/self/mounts",), pre_only=True)
plant("shmem-control-missing", "FAIL", drop=(f"{T}/shmem_enabled",), pre_only=True)
plant("enabled-during-run", "FAIL", during={f"{T}/enabled": "always [madvise] never\n"})
plant("per-size-enabled-during-run", "FAIL", during={f"{T}/hugepages-2048kB/enabled": "[always] inherit madvise never\n"})
plant("no-selection", "FAIL", pre={f"{T}/enabled": "always madvise never\n"}, pre_only=True)
plant("thp-dir-missing", "FAIL", rmdir=(T,), pre_only=True)
