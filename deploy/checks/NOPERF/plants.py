#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for NOPERF/linux.py: a fake root shaped like GB10 (paranoid 4, perf_user_access 0, arm_spe_pmu
loaded, refcnt 0, IRQ 255 count 0); each plant runs pre, applies a change, runs exit, and states the
exit verdict (or the pre verdict, for a pre-only plant). Prints 'PLANT <name> <expected> <rc> VERDICT <v>'."""
import json, os, shutil, subprocess, sys, tempfile

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
IRQ = " 255:" + "          0" * 4 + "  GICv3  21 Level     arm_spe_pmu\n"
BASE = {"proc/sys/kernel/perf_event_paranoid": "4\n", "proc/sys/kernel/perf_user_access": "0\n",
        "proc/sys/kernel/osrelease": "7.0.0-1019-nvidia\n",
        "sys/module/arm_spe_pmu/refcnt": "0\n",
        "proc/interrupts": "           CPU0       CPU1       CPU2       CPU3\n" + IRQ}

# what the trial can answer: GB10's kernel; the original Linux, where the value 4 means no more than 2; a security module's
# refusal, which comes after the description is read; a filter on the process that tries; rights that the trial must not have
REFUSED = {"caps": 0, "seccomp": 0, "counter": "EACCES", "null": "EACCES"}
OPENS = dict(REFUSED, counter="opened", null="EFAULT")
MODULE = dict(REFUSED, null="EFAULT")
FILTER = dict(REFUSED, seccomp=2)
RIGHTS = dict(REFUSED, caps=1 << 38)


def write(d, files):
    for rel, t in files.items():
        os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
        open(os.path.join(d, rel), "w").write(t)


def run(d, phase, trial):
    return subprocess.run([sys.executable, "-I", CHECK, "--root", d, "--phase", phase, "--state", os.path.join(d, "st.json")]
                          + ([] if trial is None else ["--perf-trial", json.dumps(trial)]),
                          capture_output=True, text=True, timeout=60)


def plant(name, expect, pre=None, during=None, drop=(), pre_only=False, trial=REFUSED, later=REFUSED):
    d = tempfile.mkdtemp(prefix="rta-np-")
    try:
        write(d, {k: v for k, v in dict(BASE, **(pre or {})).items() if k not in drop})
        if "sys/module/arm_spe_pmu/refcnt" in drop:
            shutil.rmtree(os.path.join(d, "sys/module/arm_spe_pmu"), ignore_errors=True)
        r = run(d, "pre", trial)
        if not pre_only:
            write(d, during or {})
            r = run(d, "exit", later)
        v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
        print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
        if os.environ.get("PLANT_VERBOSE"):
            print(r.stdout + r.stderr)
    finally:
        shutil.rmtree(d)


def other_name(name, *option):
    """The real root under another name: a planted answer must be refused there too."""
    d = tempfile.mkdtemp(prefix="rta-name-")
    try:
        os.symlink("/", os.path.join(d, "root"))
        r = subprocess.run([sys.executable, "-I", CHECK, "--root", os.path.join(d, "root"), "--phase", "pre", "--state", os.path.join(d, "st.json"),
                            *option], capture_output=True, text=True, timeout=60)
        v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
        print(f"PLANT {name} FAIL {r.returncode} {v[-1] if v and 'for planted roots only' in r.stdout + r.stderr or v and 'for plants only' in r.stdout + r.stderr else 'VERDICT NONE'}")
    finally:
        shutil.rmtree(d)


other_name("planted-answer-on-the-real-root-by-another-name", "--perf-trial", json.dumps(REFUSED))
plant("gb10-shape-quiet-run", "PASS")
plant("spe-not-loaded", "PASS", drop=("sys/module/arm_spe_pmu/refcnt",))
plant("paranoid-1-at-launch", "FAIL", pre={"proc/sys/kernel/perf_event_paranoid": "1\n"}, pre_only=True)
plant("paranoid-2", "FAIL", pre={"proc/sys/kernel/perf_event_paranoid": "2\n"}, pre_only=True)
plant("paranoid-3", "FAIL", pre={"proc/sys/kernel/perf_event_paranoid": "3\n"}, pre_only=True)
plant("paranoid-2-and-the-counter-opens", "FAIL", pre={"proc/sys/kernel/perf_event_paranoid": "2\n"}, pre_only=True, trial=OPENS)
plant("paranoid-4-but-the-counter-opens", "FAIL", pre_only=True, trial=OPENS)
plant("paranoid-4-refused-by-a-security-module", "FAIL", pre_only=True, trial=MODULE)
plant("paranoid-4-trial-under-a-filter", "FAIL", pre_only=True, trial=FILTER)
plant("paranoid-4-trial-with-rights", "FAIL", pre_only=True, trial=RIGHTS)
plant("paranoid-4-other-error", "FAIL", pre_only=True, trial=dict(REFUSED, counter="ENOSYS", null="ENOSYS"))
plant("paranoid-4-no-trial", "FAIL", pre_only=True, trial=None)
plant("counter-opens-at-exit", "FAIL", later=OPENS)
plant("paranoid-2-during-run", "FAIL", during={"proc/sys/kernel/perf_event_paranoid": "2\n"})
plant("paranoid-lowered-during-run", "FAIL", during={"proc/sys/kernel/perf_event_paranoid": "-1\n"})
plant("perf-user-access-on", "FAIL", pre={"proc/sys/kernel/perf_user_access": "1\n"}, pre_only=True)
plant("live-spe-event-at-launch", "FAIL", pre={"sys/module/arm_spe_pmu/refcnt": "1\n"}, pre_only=True)
plant("spe-irq-during-run", "FAIL", during={"proc/interrupts": BASE["proc/interrupts"].replace(" 255:          0", " 255:         17")})
plant("hwirq-number-is-not-a-count", "PASS", during={"proc/interrupts": BASE["proc/interrupts"].replace("GICv3  21", "GICv3  22")})
plant("spe-irq-line-missing", "FAIL", pre={"proc/interrupts": "           CPU0\n"}, pre_only=True)
plant("paranoid-missing", "FAIL", drop=("proc/sys/kernel/perf_event_paranoid",), pre_only=True)
plant("user-access-knob-absent-fails-closed", "FAIL", drop=("proc/sys/kernel/perf_user_access",), pre_only=True)
plant("user-access-knob-absent-pre-5.17", "PASS", drop=("proc/sys/kernel/perf_user_access",),
      pre={"proc/sys/kernel/osrelease": "5.15.0-91-generic\n"})
