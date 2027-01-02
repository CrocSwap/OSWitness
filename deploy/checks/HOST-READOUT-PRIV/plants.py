#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for HOST-READOUT-PRIV/linux.py: each builds a fake root (sysfs/procfs/dev/etc shape, files owned
by the running user; T = {root, the running user}; <root>/etc names an untrusted user eve, uid 4242) and
states the verdict the check must reach. Prints 'PLANT <name> <expected> <rc> VERDICT <v>' per plant
(C-constraint compares). PLANT_VERBOSE=1 also prints the check's output. rc 0 when every plant ran."""
import json, os, shutil, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHECK = os.path.join(HERE, "linux.py")
U, G = os.getuid(), os.getgid()
CPU = "sys/devices/system/cpu"
BASE = {  # a GB10-shaped root, everything trusted-only
    CPU + "/cpufreq/policy0/scaling_cur_freq": 0o400, CPU + "/cpufreq/policy0/cpuinfo_cur_freq": 0o400,
    CPU + "/cpufreq/policy0/cpuinfo_avg_freq": 0o400, CPU + "/cpufreq/policy0/perf_limited": 0o600,
    CPU + "/cpufreq/policy0/scaling_max_freq": 0o644,  # static capability: not a readout, never checked
    CPU + "/cpu0/acpi_cppc/feedback_ctrs": 0o400, CPU + "/cpu0/acpi_cppc/nominal_freq": 0o444,
    "sys/class/thermal/thermal_zone0/temp": 0o400, "sys/class/thermal/thermal_zone0/trip_point_0_temp": 0o444,
    "sys/class/hwmon/hwmon0/temp1_input": 0o400, "sys/class/hwmon/hwmon0/name": 0o444,
    "dev/nvidia0": 0o600, "dev/nvidiactl": 0o600,
    "proc/sys/kernel/perf_event_paranoid": 0o644, "proc/cpuinfo": 0o444,
    "proc/100/status": 0o444,  # an untrusted process without read-bypass capabilities
    "usr/bin/ping": 0o755,     # a cap_net_raw binary (not a read-bypass capability)
}
TEXT = {"proc/sys/kernel/perf_event_paranoid": "4\n", "proc/cpuinfo": "processor\t: 0\nBogoMIPS\t: 2000.00\n",
        "proc/100/status": "Name:\tbash\nUid:\t4242\t4242\t4242\t4242\nCapPrm:\t0000000000000000\n"
                           "CapEff:\t0000000000000000\nCapAmb:\t0000000000000000\n"}


def fcap(*bits):  # vfs_cap_data rev 2, effective flag set
    v = sum(1 << b for b in bits)
    return struct.pack("<IIIII", 0x02000001, v & 0xFFFFFFFF, 0, v >> 32, 0).hex()


FCAP = {"usr/bin/ping": fcap(13)}  # CAP_NET_RAW


def acl_user_read(uid):  # USER_OBJ r, USER uid r, GROUP_OBJ -, MASK r, OTHER -
    e = [(0x01, 4, 0xFFFFFFFF), (0x02, 4, uid), (0x04, 0, 0xFFFFFFFF), (0x10, 4, 0xFFFFFFFF), (0x20, 0, 0xFFFFFFFF)]
    return struct.pack("<I", 2) + b"".join(struct.pack("<HHI", *x) for x in e)


# the trial of hostlimits.perf_refused: what GB10's kernel answers, and the original Linux, where 4 means no more than 2
REFUSED = {"caps": 0, "seccomp": 0, "counter": "EACCES", "null": "EACCES"}
OPENS = dict(REFUSED, counter="opened", null="EFAULT")


def plant(name, expect, change=None, drop=(), text=None, group="", sudoers=None, fcaps=None, acl=None, chmod=None, trial=REFUSED):
    d = tempfile.mkdtemp(prefix="rta-hrp-")
    try:
        files = {k: v for k, v in BASE.items() if k not in drop}
        files.update(change or {})
        tx = dict(TEXT, **(text or {}))
        for rel, mode in files.items():
            p = os.path.join(d, rel)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, "w").write(tx.get(rel, "1\n"))
            os.chmod(p, mode)
        os.makedirs(os.path.join(d, "sys/kernel/tracing"), mode=0o700)
        os.makedirs(os.path.join(d, "etc"))
        open(os.path.join(d, "etc/passwd"), "w").write(f"root:x:0:0::/:/bin/sh\nme:x:{U}:{G}::/:/bin/sh\neve:x:4242:4242::/:/bin/sh\n")
        open(os.path.join(d, "etc/group"), "w").write(f"me:x:{G}:\neve:x:4242:\n{group}")
        if sudoers is not None:
            open(os.path.join(d, "etc/sudoers"), "w").write(sudoers)
        for rel, b in (acl or {}).items():
            os.setxattr(os.path.join(d, rel), "system.posix_acl_access", b)
        for rel, mode in (chmod or {}).items():
            os.chmod(os.path.join(d, rel), mode)
        fo = os.path.join(d, "fcaps.json")
        json.dump(dict(FCAP, **(fcaps or {})), open(fo, "w"))
        r = subprocess.run([sys.executable, "-I", CHECK, "--root", d, "--trusted", f"0,{U}", "--fcap-override", fo]
                           + ([] if trial is None else ["--perf-trial", json.dumps(trial)]),
                           capture_output=True, text=True, timeout=60)
        v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
        print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
        if os.environ.get("PLANT_VERBOSE"):
            print(r.stdout + r.stderr)
    finally:
        for rel in (chmod or {}):
            os.chmod(os.path.join(d, rel), 0o600)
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
# P2: node modes
plant("clean-gb10-shape", "PASS")
plant("absent-everything", "PASS", drop=tuple(BASE))
plant("open-scaling_cur_freq", "FAIL", {CPU + "/cpufreq/policy0/scaling_cur_freq": 0o444})
plant("open-cppc-feedback_ctrs", "FAIL", {CPU + "/cpu0/acpi_cppc/feedback_ctrs": 0o444})
plant("open-perf_limited", "FAIL", {CPU + "/cpufreq/policy0/perf_limited": 0o644})
plant("open-thermal-zone", "FAIL", {"sys/class/thermal/thermal_zone0/temp": 0o444})
plant("open-hwmon-fan", "FAIL", {"sys/class/hwmon/hwmon0/fan1_input": 0o444})
plant("open-powercap-energy", "FAIL", {"sys/class/powercap/intel-rapl:0/energy_uj": 0o444})
plant("open-nvidia-node", "FAIL", {"dev/nvidia0": 0o666})
plant("group-with-untrusted-member", "FAIL", {"sys/class/thermal/thermal_zone0/temp": 0o440}, group=f"x:x:{G}:eve\n".replace(f"x:x:{G}", "me2:x:" + str(G)))
plant("group-trusted-only", "PASS", {"sys/class/thermal/thermal_zone0/temp": 0o440})
plant("unknown-sensor-open", "FAIL", {"sys/class/hwmon/hwmon0/humidity1_input": 0o444})
plant("unknown-sensor-closed", "PASS", {"sys/class/hwmon/hwmon0/humidity1_input": 0o400})
plant("perf-paranoid-1", "FAIL", text={"proc/sys/kernel/perf_event_paranoid": "1\n"})
plant("perf-paranoid-2", "FAIL", text={"proc/sys/kernel/perf_event_paranoid": "2\n"})
plant("perf-paranoid-3", "FAIL", text={"proc/sys/kernel/perf_event_paranoid": "3\n"})
plant("perf-paranoid-4-but-the-counter-opens", "FAIL", trial=OPENS)
plant("perf-paranoid-4-no-trial", "FAIL", trial=None)
plant("cpuinfo-mhz-open", "FAIL", text={"proc/cpuinfo": "processor\t: 0\ncpu MHz\t\t: 2808.000\n"})
plant("static-caps-open-only", "PASS", {CPU + "/cpu0/acpi_cppc/nominal_freq": 0o444})
# P2b/P3 (reviewer-2 MED-2, LOW-1 b/c): grants that bypass node modes
plant("acl-only-grant", "FAIL", acl={"sys/class/thermal/thermal_zone0/temp": acl_user_read(4242)})
plant("acl-trusted-user", "PASS", acl={"sys/class/thermal/thermal_zone0/temp": acl_user_read(U)})
plant("rootequiv-sudo-untrusted", "FAIL", group="sudo:x:27:eve\n")
plant("rootequiv-sudo-trusted", "PASS", group="sudo:x:27:me\n")
plant("rootequiv-docker-untrusted", "FAIL", group="docker:x:988:eve\n")
plant("sudoers-user-untrusted", "FAIL", sudoers="Defaults env_reset\nroot ALL=(ALL:ALL) ALL\neve ALL=(ALL) ALL\n")
plant("sudoers-group-untrusted", "FAIL", sudoers="%ops ALL=(ALL) ALL\n", group="ops:x:3000:eve\n")
plant("sudoers-unknown-user", "FAIL", sudoers="ghost ALL=(ALL) ALL\n")
plant("sudoers-root-only", "PASS", sudoers="Defaults env_reset\nroot ALL=(ALL:ALL) ALL\n")
plant("sudoers-unreadable", "FAIL", sudoers="root ALL=(ALL:ALL) ALL\n", chmod={"etc/sudoers": 0o000})
plant("fcap-dac-read-search", "FAIL", {"usr/bin/reader": 0o755}, fcaps={"usr/bin/reader": fcap(2)})
plant("fcap-perfmon-hi-word", "FAIL", {"usr/bin/perfer": 0o755}, fcaps={"usr/bin/perfer": fcap(38)})
plant("fcap-trusted-only-binary", "PASS", {"usr/bin/reader": 0o700}, fcaps={"usr/bin/reader": fcap(2)})
plant("proc-untrusted-capeff", "FAIL", {"proc/4242/status": 0o444},
      text={"proc/4242/status": "Name:\tagent\nUid:\t4242\t4242\t4242\t4242\nCapPrm:\t0\nCapEff:\t0000000000000004\nCapAmb:\t0\n"})
plant("proc-untrusted-capamb-sysadmin", "FAIL", {"proc/4243/status": 0o444},
      text={"proc/4243/status": "Name:\tsvc\nUid:\t4242\t4242\t4242\t4242\nCapPrm:\t0\nCapEff:\t0\nCapAmb:\t0000000000200000\n"})
plant("proc-unreadable", "FAIL", {"proc/4244/status": 0o444}, chmod={"proc/4244/status": 0o000})
