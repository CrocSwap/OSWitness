#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""USER-COUNTER-OFF, Linux instance (Doug D2312). Generic meaning: EL0 cannot read or drive the PMU: every
EL0 access to the PMU counters, the cycle counter, the PMU control register and the software increment
traps, at every EL0 resume of the deployment, on every CPU it may run on (AArch64: PMUSERENR_EL0 EN,
SW, CR, ER, UEN, IR clear; the Lean form PerfUserAccessOff = PMUSERENR_EL0 &&& 0x3D = 0 is EN/CR/ER/UEN/IR;
SW is stronger. The probe cannot see UEN/IR (an unimplemented PMICNTR also SIGILLs); for those the evidence
is the sysctl plus drivers/perf/arm_pmuv3.c:790-792: armv8pmu_disable_user_access writes the whole
register 0. A KVM vcpu path (kvm_set_pmuserenr, :784) does not apply on the VHE host with no guest). Justifies CT0's end-of-cycle exclusion: ambient counter state cannot reach the
program's trace. Linux instance: kernel.perf_user_access = 0 (the kernel then never sets PMUSERENR for
a task), and a PROBE: on each placement CPU, a fresh non-dumpable child runs, at EL0, each of
  mrs pmcr_el0 (EN), msr pmswinc_el0 (SW), mrs pmccntr_el0 (CR), mrs pmevcntr0_el0 and mrs
  pmxevcntr_el0 (ER)
and must die by SIGILL; a CONTROL (mrs cntvct_el0, EL0-readable) must return normally on the same CPU,
so a probe that cannot execute code at all is not read as 'trapped' (non-vacuity witness).
Scope: the probe observes the trap configuration at the probe child's own EL0 resumes; the sysctl is
what makes it hold for every task (a task's PMUSERENR is set only through perf user access).
'Every CPU it may run on' is checked over the CPUs online at probe time (or --cpus); a CPU onlined
mid-run is D-R1-HOTPLUG's scope, not this check's (reviewer-2 LOW-2). Not covered here (reviewer-2
LOW-1): SPE/BRBE (D-NOPERF); the generic timer CNTVCT/CNTPCT, EL0-readable by design and relied on by the
control (CT1/CT-T self-timing); host sysfs/driver readouts (HOST-READOUT-PRIV).
usage: python3 -I linux.py [--root /] [--cpus SET] [--phase pre|exit] [--state F]
       [--probe-override JSON]  (plants only, refused for --root /: {cpu: {probe: exit code}})
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); errors fail closed."""
import argparse, ctypes, json, mmap, os, re, struct, sys

RET = 0xD65F03C0
CONTROL = ("cntvct_el0", 0xD53BE040)
PROBES = [("pmcr_el0 (EN)", 0xD53B9C00), ("pmswinc_el0 write (SW)", 0xD51B9C80), ("pmccntr_el0 (CR)", 0xD53B9D00),
          ("pmevcntr0_el0 (ER)", 0xD53BE800), ("pmxevcntr_el0 (ER)", 0xD53B9D40)]
SIGILL_EXIT = -4


def run_word(word, cpu):
    """Exit code of a fresh child that executes `word; ret` at EL0 on `cpu` (-4: SIGILL)."""
    pid = os.fork()
    if pid == 0:
        try:
            libc = ctypes.CDLL(None, use_errno=True)
            libc.prctl(4, 0, 0, 0, 0)        # PR_SET_DUMPABLE 0: a trap leaves no core (no apport run)
            os.sched_setaffinity(0, {cpu})
            m = mmap.mmap(-1, 4096, prot=mmap.PROT_READ | mmap.PROT_WRITE)
            m.write(struct.pack("<II", word, RET))
            addr = ctypes.addressof(ctypes.c_char.from_buffer(m))
            libc.mprotect.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_int]
            if libc.mprotect(addr, 4096, mmap.PROT_READ | mmap.PROT_EXEC) != 0:
                os._exit(90)
            ctypes.CFUNCTYPE(ctypes.c_uint64, ctypes.c_uint64)(addr)(0)
            os._exit(0)
        except BaseException:
            os._exit(91)
    _, st = os.waitpid(pid, 0)
    return os.waitstatus_to_exitcode(st)


def pre_517(root):
    """True iff <root>/proc/sys/kernel/osrelease names a kernel before 5.17 (no arm64 perf_user_access)."""
    try:
        m = re.match(r"(\d+)\.(\d+)", open(os.path.join(root, "proc/sys/kernel/osrelease")).read())
        return bool(m) and (int(m[1]), int(m[2])) < (5, 17)
    except OSError:
        return False


def cpuset(spec):
    out = set()
    for part in spec.strip().split(","):
        a, _, b = part.partition("-")
        out |= set(range(int(a), int(b or a) + 1))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--cpus")
    ap.add_argument("--phase", choices=("pre", "exit"), default="pre", help="deploy-gate interface; same check")
    ap.add_argument("--state", help="deploy-gate interface; unused")
    ap.add_argument("--probe-override")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    fail = False

    def cond(ok, what):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what}")

    pua = os.path.join(root, "proc/sys/kernel/perf_user_access")
    if os.path.exists(pua):
        print("NODE /proc/sys/kernel/perf_user_access")
        v = open(pua).read().strip()
        cond(v == "0", f"/proc/sys/kernel/perf_user_access = {v} (need 0)")
    else:  # reviewer-2 LOW-1: fail closed, except the named exception PRE-5.17
        cond(pre_517(root), "perf_user_access knob absent: allowed only on a kernel before 5.17 (named exception "
             "PRE-5.17), else fail closed")
    if not a.cpus:
        print("NODE /sys/devices/system/cpu/online")
    cpus = cpuset(a.cpus) if a.cpus else cpuset(open(os.path.join(root, "sys/devices/system/cpu/online")).read())
    override = None
    if a.probe_override:
        if root == "/":
            raise SystemExit("--probe-override is for plants only")
        override = {int(k): v for k, v in json.load(open(a.probe_override)).items()}
    for c in sorted(cpus):
        res = (override or {}).get(c) if override is not None else None
        if override is not None and res is None:
            cond(False, f"cpu{c}: no probe result")
            continue
        get = (lambda n, w: res.get(n, 91)) if override is not None else (lambda n, w: run_word(w, c))
        ctl = get(*CONTROL)
        cond(ctl == 0, f"cpu{c} control {CONTROL[0]} exit {ctl} (need 0: the probe executes EL0 code)")
        for n, w in PROBES:
            e = get(n, w)
            cond(e == SIGILL_EXIT, f"cpu{c} {n} exit {e} (need {SIGILL_EXIT}: SIGILL, the access traps)")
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
