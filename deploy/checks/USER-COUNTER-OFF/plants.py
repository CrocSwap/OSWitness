#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for USER-COUNTER-OFF/linux.py: a fake root (perf_user_access, cpu online list) and synthetic probe
results (--probe-override: the EL0 probe cannot be faked on real hardware), plus one REAL probe run of
cpu0 under a fake root whose sysctl is 0, which must PASS on hardware that traps (GB10). Prints
'PLANT <name> <expected> <rc> VERDICT <v>'."""
import json, os, shutil, subprocess, sys, tempfile

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
NAMES = ["pmcr_el0 (EN)", "pmswinc_el0 write (SW)", "pmccntr_el0 (CR)", "pmevcntr0_el0 (ER)", "pmxevcntr_el0 (ER)"]
TRAP = dict({n: -4 for n in NAMES}, cntvct_el0=0)


def plant(name, expect, pua="0", online="0-1", probes=None, real=False, args=(), osrelease="7.0.0"):
    d = tempfile.mkdtemp(prefix="rta-uco-")
    try:
        os.makedirs(os.path.join(d, "proc/sys/kernel"))
        os.makedirs(os.path.join(d, "sys/devices/system/cpu"))
        if pua is not None:
            open(os.path.join(d, "proc/sys/kernel/perf_user_access"), "w").write(pua + "\n")
        open(os.path.join(d, "sys/devices/system/cpu/online"), "w").write(online + "\n")
        open(os.path.join(d, "proc/sys/kernel/osrelease"), "w").write(osrelease + "\n")
        cmd = [sys.executable, "-I", CHECK, "--root", d, *args]
        if not real:
            json.dump(probes if probes is not None else {"0": TRAP, "1": TRAP}, open(os.path.join(d, "p.json"), "w"))
            cmd += ["--probe-override", os.path.join(d, "p.json")]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
        print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
        if os.environ.get("PLANT_VERBOSE"):
            print(r.stdout + r.stderr)
    finally:
        shutil.rmtree(d)


plant("all-trap", "PASS")
plant("no-knob-new-kernel-fails-closed", "FAIL", pua=None, osrelease="7.0.0-1019-nvidia")
plant("no-knob-pre-5.17-named-exception", "PASS", pua=None, osrelease="5.15.0-91-generic")
plant("perf-user-access-1", "FAIL", pua="1")
plant("cycle-counter-readable-cpu1", "FAIL", probes={"0": TRAP, "1": dict(TRAP, **{"pmccntr_el0 (CR)": 0})})
plant("event-counter-readable", "FAIL", probes={"0": dict(TRAP, **{"pmevcntr0_el0 (ER)": 0}), "1": TRAP})
plant("swinc-writable", "FAIL", probes={"0": dict(TRAP, **{"pmswinc_el0 write (SW)": 0}), "1": TRAP})
plant("control-traps-vacuous-probe", "FAIL", probes={"0": dict(TRAP, cntvct_el0=-4), "1": TRAP})
plant("probe-harness-error", "FAIL", probes={"0": dict(TRAP, cntvct_el0=91), "1": TRAP})
plant("placement-cpu-unprobed", "FAIL", online="0-2")
plant("real-probe-cpu0", "PASS", online="0", real=True)
