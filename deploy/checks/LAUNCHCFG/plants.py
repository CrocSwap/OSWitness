#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for launchcfg.py. The parent launches it DIRTY: a variable in the environment, SIGINT,
SIGQUIT (what a bash '&' job inherits), SIGUSR1 and SIGTERM ignored, SIGUSR2 blocked, fds 7 and 9
open, RLIMIT_STACK soft 1 MiB. With every step, the exec'd target (a dynamic /bin tool, so
--interp-ok) must see exactly the declared environment, SigBlk = SigIgn = 0, fds 0-2 only and the
declared RLIMIT_STACK, in the SAME pid; with one step skipped, or a declared fact that cannot hold,
launchcfg must refuse the exec (rc 6). Prints 'PLANT <name> <expected> <rc> VERDICT <v>'."""
import os, resource, signal, subprocess, sys, tempfile

H = os.path.join(os.path.dirname(os.path.abspath(__file__)), "launchcfg.py")
STACK = "STACK=8388608:unlimited"


def dirty():
    for s in (signal.SIGINT, signal.SIGQUIT, signal.SIGUSR1, signal.SIGTERM):
        signal.signal(s, signal.SIG_IGN)
    signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGUSR2])
    resource.setrlimit(resource.RLIMIT_STACK, (1 << 20, resource.RLIM_INFINITY))
    for fd in (7, 9):
        os.dup2(1, fd)
        os.set_inheritable(fd, True)


def launch(opts, target):
    return subprocess.run([sys.executable, "-I", H, *opts, "--", *target], capture_output=True,
                          text=True, timeout=60, env={"SECRET": "x", "PATH": "/usr/bin"},
                          preexec_fn=dirty, close_fds=False)


def plant(name, expect, opts, want_env=None, need_err=None):
    """Targets are single /bin tools (no shell: a shell adds PWD and holds pipe fds itself)."""
    r = launch(opts, ["/bin/cat", "/proc/self/status", "/proc/self/limits"])
    ok = False
    if r.returncode == 0:
        kv = dict(l.split(":", 1) for l in r.stdout.splitlines() if ":" in l)
        stack = [l.split()[3:5] for l in r.stdout.splitlines() if l.startswith("Max stack")][0]
        f = launch(opts, ["/bin/ls", "/proc/self/fd"])
        e = launch(opts, ["/usr/bin/env"])
        fds = sorted(int(x) for x in f.stdout.split())
        same_pid = f"pid {kv['Pid'].strip()} " in r.stderr
        # ls holds one fd (its directory listing) open itself: fds 0-2 plus that one (the image fd
        # was close-on-exec and is gone)
        ok = (int(kv["SigBlk"], 16) == 0 and int(kv["SigIgn"], 16) == 0
              and kv["Seccomp"].strip() == "0" and fds[:3] == [0, 1, 2] and len(fds) <= 4
              and stack == ["8388608", "unlimited"] and sorted(e.stdout.splitlines())
              == sorted(want_env or []) and same_pid and f.returncode == 0 and e.returncode == 0)
    elif need_err is not None and need_err not in r.stderr:
        print(f"PLANT {name} {expect} 1 VERDICT NONE (missing: {need_err})")
        return
    v = "PASS" if ok else "FAIL"
    print(f"PLANT {name} {expect} {0 if ok else 1} VERDICT {v}"
          f"{'' if r.returncode in (0, 6) else f' (rc {r.returncode})'}")
    if os.environ.get("PLANT_VERBOSE"):
        print(r.stdout[:300] + r.stderr)


B = ["--interp-ok", "--rlimit", STACK]
plant("dirty-parent-all-steps", "PASS", B)
plant("declared-env-only", "PASS", B + ["--env", "RTA_GATE_NONCE=n1", "--env", "A=b c"],
      want_env=["A=b c", "RTA_GATE_NONCE=n1"])
plant("env-not-cleared", "FAIL", B + ["--skip", "env"], need_err="'SECRET'] != declared []")
plant("mask-not-cleared", "FAIL", B + ["--skip", "mask"], need_err="SigBlk = 0x800")
plant("sig-ign-not-reset", "FAIL", B + ["--skip", "ign"], need_err="SigIgn")
plant("fds-not-closed", "FAIL", B + ["--skip", "fds"], need_err="open fds [0, 1, 2, 3, 7, 9] (need exactly [0, 1, 2] + the close-on-exec image fd 3)")
plant("rlimit-not-set", "FAIL", B + ["--skip", "rlimit"], need_err="RLIMIT_STACK = (1048576")
plant("rlimit-undeclared-stack-differs", "FAIL", ["--interp-ok"])
plant("dynamic-exe-without-interp-ok", "FAIL", ["--rlimit", STACK], need_err="has PT_INTERP")
import hashlib
CAT = hashlib.sha256(open("/bin/cat", "rb").read()).hexdigest()
r = launch(B + ["--sha", CAT], ["/bin/cat", "/proc/self/status"])
print(f"PLANT sha-matches-exec-by-fd PASS {0 if r.returncode == 0 and 'sha256 ' + CAT in r.stderr else 1} "
      f"VERDICT {'PASS' if r.returncode == 0 and 'sha256 ' + CAT in r.stderr else 'FAIL'}")
r = launch(B + ["--sha", "0" * 64], ["/bin/cat", "/proc/self/status"])
print(f"PLANT sha-mismatch-refused FAIL {0 if r.returncode == 0 else 1} "
      f"VERDICT {'PASS' if r.returncode == 0 else 'FAIL' if '!= --sha' in r.stderr else 'NONE'}")
r = launch(B, ["/bin/cat", "/proc/self/status"])
ok = r.returncode == 0 and "'MEMLOCK': (" in r.stderr and "'NOFILE': (" in r.stderr
print(f"PLANT record-has-every-rlimit PASS {0 if ok else 1} VERDICT {'PASS' if ok else 'FAIL'}")
d = tempfile.mkdtemp(prefix="rta-lc-")
try:
    nr = os.path.join(d, "sh")
    open(nr, "wb").write(open("/bin/sh", "rb").read())
    os.chmod(nr, 0o111)    # executable, not readable: exec would clear dumpable
    r = launch(B, [nr, "-c", "true"])
    ok = r.returncode == 0
    miss = "not readable by the caller" not in r.stderr
    print(f"PLANT unreadable-exe-dumpable-cleared FAIL {0 if ok else 1} "
          f"VERDICT {'NONE (missing reason)' if miss and not ok else 'PASS' if ok else 'FAIL'}")
finally:
    os.chmod(nr, 0o700)
    import shutil
    shutil.rmtree(d)
r = launch(B, ["relative/cmd"])
print(f"PLANT relative-cmd-refused FAIL {0 if r.returncode == 0 else 1} "
      f"VERDICT {'PASS' if r.returncode == 0 else 'FAIL'}")

# --- key fd (Doug D2406): the launcher passes the key file as fd K; the record names its identity
import shutil
d = tempfile.mkdtemp(prefix="rta-lc-key-", dir="/var/tmp" if os.path.isdir("/var/tmp") else None)
try:
    key = os.path.join(d, "process.key")
    open(key, "wb").write(os.urandom(32))
    os.chmod(key, 0o400)
    KB = B + ["--key-fd", "5", "--key-file", key]

    def kplant(name, expect, opts, target, ok_fn, need=None):
        r = launch(opts, target)
        ok = r.returncode == 0 and ok_fn(r)
        miss = need is not None and r.returncode != 0 and need not in r.stderr
        v = "NONE (missing: %s)" % need if miss else ("PASS" if ok else "FAIL")
        print(f"PLANT {name} {expect} {0 if ok else 1} VERDICT {v}")
        if os.environ.get("PLANT_VERBOSE"):
            print(r.stdout[:300] + r.stderr)
    ino = os.stat(key).st_ino
    # the deployment sees fd 5 open on the key file (readlink), fds 0-2 + 5 (+ ls's own)
    kplant("key-fd-inherited-and-recorded", "PASS", KB, ["/bin/ls", "-l", "/proc/self/fd"],
           lambda r: f"5 -> {key}" in r.stdout and f"keyfd 5 keyfile {key}" in r.stderr
           and f"ino {ino} mode 0400" in r.stderr and "fds [0, 1, 2, 5]" in r.stderr)
    kplant("key-contents-not-in-record", "PASS", KB, ["/bin/true"],
           lambda r: open(key, "rb").read().hex() not in r.stderr and "keyfd 5" in r.stderr)
    kplant("key-fd-readable-by-deployment", "PASS", KB, ["/bin/cat", "/proc/self/fdinfo/5"],
           lambda r: "flags:" in r.stdout and int(r.stdout.split("flags:")[1].split()[0], 8)
           & 0o3 == 0)
    kplant("key-fd-cloexec-refused", "FAIL", KB + ["--skip", "keyinh"], ["/bin/true"],
           lambda r: True, need="is close-on-exec")
    os.chmod(key, 0o440)
    kplant("key-file-group-readable-refused", "FAIL", KB, ["/bin/true"], lambda r: True,
           need="has group/other bits")
    os.chmod(key, 0o400)
    kplant("key-file-missing-refused", "FAIL", B + ["--key-fd", "5", "--key-file", key + ".no"],
           ["/bin/true"], lambda r: True, need="FileNotFoundError")
    ln = os.path.join(d, "link.key")
    os.symlink(key, ln)
    kplant("key-file-symlink-refused", "FAIL", B + ["--key-fd", "5", "--key-file", ln],
           ["/bin/true"], lambda r: True, need="LAUNCHCFG FAIL")
    kplant("key-fd-below-3-refused", "FAIL", B + ["--key-fd", "2", "--key-file", key],
           ["/bin/true"], lambda r: r.returncode == 0)
    kplant("key-size-matches", "PASS", KB + ["--key-size", "32"], ["/bin/true"],
           lambda r: "size 32 fstype 0xef53" in r.stderr or ("size 32 fstype" in r.stderr))
    kplant("key-size-mismatch-refused", "FAIL", KB + ["--key-size", "31"], ["/bin/true"],
           lambda r: True, need="need --key-size 31")
    fifo = os.path.join(d, "fifo.key")
    os.mkfifo(fifo, 0o600)
    kplant("key-file-fifo-fails-closed", "FAIL", B + ["--key-fd", "5", "--key-file", fifo],
           ["/bin/true"], lambda r: True, need="is not a regular file")
    if os.path.isdir("/dev/shm") and os.access("/dev/shm", os.W_OK):
        shm = tempfile.mkdtemp(prefix="rta-lc-key-", dir="/dev/shm")
        try:
            sk = os.path.join(shm, "process.key")
            open(sk, "wb").write(os.urandom(32))
            os.chmod(sk, 0o400)
            kplant("key-file-on-tmpfs-refused", "FAIL", B + ["--key-fd", "5", "--key-file", sk],
                   ["/bin/true"], lambda r: True, need="is on tmpfs")
        finally:
            os.chmod(sk, 0o600)
            shutil.rmtree(shm)
    # --- D2410 path route: the key path is an ARGUMENT; no extra fd is inherited
    PB = B + ["--key-file", key, "--key-size", "32"]
    kplant("keypath-arg-recorded-no-extra-fd", "PASS", PB, ["/bin/ls", "/proc/self/fd", key],
           lambda r: f"keypath {key} dev" in r.stderr and "fds [0, 1, 2]" in r.stderr
           and key in r.stdout and "fstype 0x" in r.stderr
           and [int(x) for x in r.stdout.split("/proc/self/fd:")[1].split()][:3] == [0, 1, 2]
           and len(r.stdout.split("/proc/self/fd:")[1].split()) <= 4)
    kplant("keypath-contents-not-in-record", "PASS", PB, ["/bin/ls", key],
           lambda r: open(key, "rb").read().hex() not in r.stderr)
    kplant("keypath-not-an-argument-refused", "FAIL", PB, ["/bin/true"], lambda r: True,
           need="is not an argument of the deployment")
    os.chmod(key, 0o404)
    kplant("keypath-other-readable-refused", "FAIL", PB, ["/bin/ls", key], lambda r: True,
           need="has group/other bits")
    os.chmod(key, 0o400)
    kplant("keypath-size-mismatch-refused", "FAIL", B + ["--key-file", key, "--key-size", "16"],
           ["/bin/ls", key], lambda r: True, need="need --key-size 16")
    kplant("keypath-symlink-refused", "FAIL", B + ["--key-file", ln], ["/bin/ls", ln],
           lambda r: True, need="LAUNCHCFG FAIL")
    kplant("keypath-fifo-fails-closed", "FAIL", B + ["--key-file", fifo], ["/bin/ls", fifo],
           lambda r: True, need="is not a regular file")
    if os.path.isdir("/dev/shm") and os.access("/dev/shm", os.W_OK):
        shm = tempfile.mkdtemp(prefix="rta-lc-key-", dir="/dev/shm")
        try:
            sk = os.path.join(shm, "process.key")
            open(sk, "wb").write(os.urandom(32))
            os.chmod(sk, 0o400)
            kplant("keypath-on-tmpfs-refused", "FAIL", B + ["--key-file", sk], ["/bin/ls", sk],
                   lambda r: True, need="is on tmpfs")
        finally:
            os.chmod(sk, 0o600)
            shutil.rmtree(shm)
    wd = os.path.join(d, "open")
    os.mkdir(wd)
    os.chmod(wd, 0o777)     # group/other-writable, not sticky: another uid could swap the key
    wk = os.path.join(wd, "process.key")
    open(wk, "wb").write(os.urandom(32))
    os.chmod(wk, 0o400)
    kplant("keypath-dir-other-writable-refused", "FAIL", B + ["--key-file", wk], ["/bin/ls", wk],
           lambda r: True, need="writable without the sticky bit")
    os.chmod(wd, 0o1777)    # sticky: others cannot replace our file
    kplant("keypath-dir-sticky-ok", "PASS", B + ["--key-file", wk], ["/bin/ls", wk],
           lambda r: f"keypath {wk}" in r.stderr)
    os.chmod(wd, 0o700)
    lk = os.path.join(d, "linkdir")
    os.symlink(wd, lk)       # a symlinked ANCESTOR (the file itself is not a link)
    kplant("keypath-symlinked-parent-refused", "FAIL", B + ["--key-file", lk + "/process.key"],
           ["/bin/ls", lk + "/process.key"], lambda r: True, need="is not canonical")
    kplant("key-fd-without-file-refused", "FAIL", B + ["--key-fd", "5"], ["/bin/true"],
           lambda r: r.returncode == 0)
finally:
    import shutil
    for f in os.listdir(d):
        try:
            q = os.path.join(d, f)
            if not os.path.islink(q):    # chmod follows links: leave them alone
                os.chmod(q, 0o700 if os.path.isdir(q) else 0o600)
        except OSError:
            pass
    shutil.rmtree(d)

# --- D-LINUXMAP (iv): the image is not DAX (statx STATX_ATTR_DAX); GB10 has no DAX fs, so fake it
r = launch(B, ["/bin/true"])
ok = r.returncode == 0 and "dax 0 (" in r.stderr
print(f"PLANT image-not-dax-recorded PASS {0 if ok else 1} VERDICT {'PASS' if ok else 'FAIL'}")
r = launch(B + ["--fake-statx-attr", "200000"], ["/bin/true"])
ok = r.returncode == 0
miss = "is DAX" not in r.stderr
print(f"PLANT image-dax-refused FAIL {0 if ok else 1} "
      f"VERDICT {'NONE (missing reason)' if miss and not ok else 'PASS' if ok else 'FAIL'}")
r = launch(B + ["--fake-statx-attr", "100000"], ["/bin/true"])   # another attr bit (verity)
ok = r.returncode == 0
print(f"PLANT other-statx-attr-ok PASS {0 if ok else 1} VERDICT {'PASS' if ok else 'FAIL'}")
r = launch(B + ["--fake-statx-mask", "100000"], ["/bin/true"])   # the fs does not report DAX
ok = r.returncode == 0
miss = "does not report DAX" not in r.stderr
print(f"PLANT fs-not-reporting-dax-refused FAIL {0 if ok else 1} "
      f"VERDICT {'NONE (missing reason)' if miss and not ok else 'PASS' if ok else 'FAIL'}")
# reviewer-2 LOW-1: a hooked run's record never matches the deploy's '^LAUNCHCFG PASS pid' wait
r = launch(B + ["--fake-statx-attr", "0"], ["/bin/true"])
import re as _re
ok = r.returncode == 0 and not _re.search(r"^LAUNCHCFG PASS pid", r.stderr, _re.M) \
    and "LAUNCHCFG PLANT-HOOK fake-statx-attr PASS pid" in r.stderr
print(f"PLANT plant-hook-marked-not-deployable PASS {0 if ok else 1} "
      f"VERDICT {'PASS' if ok else 'FAIL'}")

# --- NOPTRACE's launch facts: the user namespace, and a PR_SET_PTRACER exception set before exec
import ctypes, time
libc = ctypes.CDLL(None, use_errno=True)


def in_userns():
    if libc.unshare(0x10000000) != 0:    # CLONE_NEWUSER
        raise OSError(ctypes.get_errno(), "unshare")


r = subprocess.run([sys.executable, "-I", H, *B, "--", "/bin/true"], capture_output=True, text=True,
                   timeout=60, env={}, preexec_fn=in_userns)
print(f"PLANT user-namespace-refused FAIL {0 if r.returncode == 0 else 1} VERDICT "
      f"{'PASS' if r.returncode == 0 else 'FAIL' if 'uid_map' in r.stderr else 'NONE'}")


def opened(argv):
    """Can an unrelated process of the same user open the target's memory, when an exception for
    everyone was set before the exec? (The opener is this process's other child, no ancestor.)"""
    p = subprocess.Popen(argv, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, env={},
                         preexec_fn=lambda: libc.prctl(0x59616D61, ctypes.c_ulong(-1), 0, 0, 0))
    try:
        for _ in range(100):
            time.sleep(0.05)
            if open(f"/proc/{p.pid}/comm").read().strip() == "sleep":
                break
        q = subprocess.run([sys.executable, "-I", "-c", f"open('/proc/{p.pid}/mem', 'rb')"],
                           capture_output=True, text=True)
        return "yes" if q.returncode == 0 else "no" if "PermissionError" in q.stderr else "error"
    finally:
        p.kill()
        p.wait()


if os.geteuid() != 0 and open("/proc/sys/kernel/yama/ptrace_scope").read().strip() == "1":
    a = opened(["/bin/sleep", "20"])
    b = opened([sys.executable, "-I", H, *B, "--", "/bin/sleep", "20"])
    v = "PASS" if (a, b) == ("yes", "no") else "NONE"
    print(f"PLANT ptracer-exception-cleared PASS {0 if v == 'PASS' else 1} VERDICT {v} "
          f"(opened without the launcher: {a}; with it: {b})")
