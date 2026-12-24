#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for NOPTRACE/linux.py. FAKE roots, both ways for the host part (ptrace_scope) and the
FAIL directions of the per-process part (a fake root cannot make a root-owned status file);
REAL probes on --root / (run as non-root): a child that drops dumpable PASSes and a second thread
counts; a dumpable child FAILs; a non-dumpable child that PTRACE_TRACEMEs (TracerPid = this
process) FAILs. Prints 'PLANT <name> <expected> <rc> VERDICT <v>'; a plant whose reason line is
missing prints 'VERDICT NONE'."""
import ctypes, os, shutil, signal, struct, subprocess, sys, tempfile, threading, time

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
SCOPE = "proc/sys/kernel/yama/ptrace_scope"
PID = 4242
ME = os.geteuid()


def status(euid, tracer="0", seccomp="2"):
    return (f"Name:\tprocess\nUid:\t{euid}\t{euid}\t{euid}\t{euid}\nTracerPid:\t{tracer}\n"
            f"Seccomp:\t{seccomp}\n")


TEST_ALLOW = "64,93"   # synthetic write and exit


def write(d, files):
    for rel, t in files.items():
        os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
        open(os.path.join(d, rel), "w").write(t)


def run(root, phase, st, pids, allow=TEST_ALLOW):
    return subprocess.run([sys.executable, "-I", CHECK, "--root", root, "--phase", phase, "--state",
                           st, *sum((["--pid", str(p)] for p in pids), []),
                           *(["--filter-allow", allow] if allow is not None else [])],
                          capture_output=True, text=True, timeout=60)


def report(name, expect, r, need=()):
    v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
    for n in need:
        if n not in r.stdout:
            v = [f"VERDICT NONE (missing: {n})"]
    print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
    if os.environ.get("PLANT_VERBOSE"):
        print(r.stdout + r.stderr)


def plant(name, expect, files, pids=(), during=None, pre_only=False, need=(), allow=TEST_ALLOW):
    d = tempfile.mkdtemp(prefix="rta-noptrace-")
    try:
        write(d, files)
        st = os.path.join(d, "st.json")
        r = run(d, "pre", st, pids, allow)
        if not pre_only:
            write(d, during or {})
            r = run(d, "exit", st, pids, allow)
        report(name, expect, r, ([f"NODE /{SCOPE}"] if SCOPE in files else []) + list(need))
    finally:
        shutil.rmtree(d)


def proc(euid, tracer="0"):
    s = status(euid, tracer)
    assert "Seccomp:\t2" in s
    return {f"proc/{PID}/status": s, f"proc/{PID}/task/{PID}/status": s,
            f"proc/{PID}/uid_map": "         0          0 4294967295\n"}


plant("scope-1-no-pid", "FAIL", {SCOPE: "1\n"}, pre_only=True, need=("need --pid",))
plant("scope-0", "FAIL", {SCOPE: "0\n"}, pre_only=True, need=("ptrace_scope = 0",))
plant("scope-missing", "FAIL", {}, pre_only=True)
plant("dumpable-process", "FAIL", dict({SCOPE: "1\n"}, **proc(ME)), pids=(PID,), pre_only=True,
      need=("dumpable)",))
plant("root-deployment", "FAIL", dict({SCOPE: "2\n"}, **proc(0)), pids=(PID,), pre_only=True,
      need=("root deployment",))
plant("traced-thread", "FAIL", dict({SCOPE: "1\n"}, **proc(ME, "777")), pids=(PID,), pre_only=True,
      need=("TracerPid 777",))
plant("other-user-namespace", "FAIL", {SCOPE: "1\n", **proc(ME), f"proc/{PID}/uid_map":
      f"         0 {ME:10d}          1\n"}, pids=(PID,), pre_only=True, need=("FAIL pid 4242: uid_map",))
plant("uid-map-missing", "FAIL", {SCOPE: "1\n", f"proc/{PID}/status": status(ME),
      f"proc/{PID}/task/{PID}/status": status(ME)}, pids=(PID,), pre_only=True, need=("uid_map",))
plant("tracerpid-missing", "FAIL", dict({SCOPE: "1\n", **proc(ME)},
      **{f"proc/{PID}/task/{PID}/status": "Name:\tprocess\n"}), pids=(PID,), pre_only=True)
plant("pid-without-threads", "FAIL", {SCOPE: "1\n", f"proc/{PID}/status": status(ME),
      f"proc/{PID}/uid_map": proc(ME)[f"proc/{PID}/uid_map"]}, pids=(PID,), pre_only=True,
      need=("0 thread(s)",))
plant("scope-lowered-during-run", "FAIL", {SCOPE: "2\n"}, during={SCOPE: "1\n"})
plant("not-under-filter", "FAIL", dict({SCOPE: "1\n", **proc(ME)},
      **{f"proc/{PID}/task/{PID}/status": status(ME, seccomp="0")}),
      pids=(PID,), pre_only=True, need=("Seccomp 0 (need 2",))
for n, why in ((167, "prctl"), (117, "ptrace"), (221, "execve"), (281, "execveat")):
    plant(f"allowlist-has-{why}", "FAIL", {SCOPE: "1\n"}, pre_only=True, allow=TEST_ALLOW + f",{n}",
          need=(f"NO, allows [{n}]",))
plant("no-filter-allow", "FAIL", {SCOPE: "1\n"}, pre_only=True, allow=None, need=("needs --filter-allow",))


def real(name, expect, dumpable, traceme, need, extra_thread=False, userns=False):
    rd, wr = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(rd)
        libc = ctypes.CDLL(None, use_errno=True)
        if userns and libc.unshare(0x10000000) != 0:    # CLONE_NEWUSER
            os._exit(1)
        if traceme:
            libc.ptrace(0, 0, 0, 0)               # PTRACE_TRACEME
        if not dumpable:
            libc.prctl(4, 0, 0, 0, 0)             # PR_SET_DUMPABLE 0
        libc.prctl(38, 1, 0, 0, 0)                # PR_SET_NO_NEW_PRIVS, then an allow-all filter
        filt = ctypes.create_string_buffer(struct.pack("HBBI", 0x06, 0, 0, 0x7fff0000))
        prog = ctypes.create_string_buffer(struct.pack("HxxxxxxQ", 1, ctypes.addressof(filt)))
        libc.syscall(277, 1, 0, prog)             # seccomp(SET_MODE_FILTER): Seccomp 2
        if extra_thread:
            threading.Thread(target=time.sleep, args=(30,), daemon=True).start()
        os.write(wr, b"r")
        time.sleep(30)
        os._exit(0)
    os.close(wr)
    if not os.read(rd, 1):
        os.waitpid(pid, 0)
        print(f"PLANT {name} {expect} 1 VERDICT NONE (the child did not start)")
        return
    d = tempfile.mkdtemp(prefix="rta-noptrace-real-")
    try:
        report(name, expect, run("/", "pre", os.path.join(d, "st.json"), (pid,)), need)
    finally:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
        shutil.rmtree(d)


try:
    real_scope = int(open("/" + SCOPE).read())
except (OSError, ValueError):
    real_scope = -1
if ME != 0 and real_scope >= 1:
    real("real-nondumpable", "PASS", False, False, ("status owner 0",))
    real("real-nondumpable-two-threads", "PASS", False, False, ("2 thread(s)",), extra_thread=True)
    real("real-dumpable", "FAIL", True, False, ("dumpable)",))
    real("real-user-namespace", "FAIL", False, False, ("uid_map",), userns=True)
    real("real-traced", "FAIL", False, True, (f"TracerPid {os.getpid()}",))
