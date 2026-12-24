#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for SECRET-NOSWAP/linux.py, both ways. FAKE roots (smaps / status / limits text plus a
strace -f -y log): lock-then-input PASSes; unlocked, half-locked, unmapped, over the memlock
bound, core dumps possible, allowlist outside the safe set (munlock, munmap, brk, execve), input
read or (with --input getrandom) getrandom BEFORE the lock (reviewer-2 MED-1), munlock / munmap
of a secret range before the seal (LOW-2), no input in the trace, missing --pid / --secret /
--trace / --filter-allow FAIL; per-run ranges from a run record (page-rounded) and a locked
[stack] with --lock-stack PASS, an unlocked [stack] FAILs. REAL probes on --root / under strace:
a child that mlock2()s its secret pages and then reads its key PASSes; key read before the lock
FAILs; munlock before the seal FAILs; not locked FAILs; non-dumpable live smaps gives a clear
EACCES FAIL and PASSes from its recorded smaps.
Prints 'PLANT <name> <expected> <rc> VERDICT <v>'; a plant whose reason line is missing prints
'VERDICT NONE'."""
import os, shutil, signal, subprocess, sys, tempfile

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
PID = 4242
ALLOW = "64,93"   # synthetic write and exit
ME = os.geteuid()
KEY = "/run/process/key.bin"


def vma(lo, hi, locked, name=""):
    kb = (hi - lo) // 1024 if locked else 0
    return (f"{lo:x}-{hi:x} rw-p 00000000 00:00 0 {name}\nRss: {kb} kB\nLocked: {kb} kB\n"
            f"VmFlags: rd wr mr mw me ac{' lo' if locked else ''} \n")


def tr(*calls):
    return "".join(f"{PID} {c}\n" for c in calls)


LOCK = "mlock(0x10000, 4096)        = 0"
READ = f"read(3<{KEY}>, \"\\x01\\x02\"..., 32) = 32"
SEAL = "seccomp(SECCOMP_SET_MODE_FILTER, 0, {len=12, filter=0xaaaa0000}) = 0"
FORK = "clone(child_stack=NULL, flags=CLONE_CHILD_CLEARTID|SIGCHLD, child_tidptr=0xffff00d0) = 77"
TRACE = tr("openat(AT_FDCWD, \"/etc/ld.so.cache\", O_RDONLY) = 3</etc/ld.so.cache>",
           "read(3</etc/ld.so.cache>, \"\"..., 832) = 832", LOCK,
           f"openat(AT_FDCWD, \"{KEY}\", O_RDONLY) = 3<{KEY}>", READ, SEAL)


def files(smaps, dump_limit="0", trace=TRACE):
    return {f"proc/{PID}/smaps": smaps,
            f"proc/{PID}/status": f"Name:\tprocess\nUid:\t{ME}\t{ME}\t{ME}\t{ME}\n",
            f"proc/{PID}/limits": f"Max core file size        {dump_limit}            unlimited  bytes\n",
            "proc/swaps": "Filename Type Size Used Priority\n/swap.img file 16 8 -1\n",
            "trace.txt": trace}


def run(root, st, pid, secrets, allow, extra=(), trace=None, inputs=(KEY,)):
    return subprocess.run([sys.executable, "-I", CHECK, "--root", root, "--phase", "pre",
                           "--state", st, *(["--pid", str(pid)] if pid else []),
                           *sum((["--secret", x] for x in secrets), []),
                           *sum((["--input", x] for x in inputs), []),
                           *(["--trace", trace] if trace else []),
                           *(["--filter-allow", allow] if allow is not None else []), *extra],
                          capture_output=True, text=True, timeout=60)


def report(name, expect, r, need=()):
    v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
    for n in need:
        if n not in r.stdout:
            v = [f"VERDICT NONE (missing: {n})"]
    print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
    if os.environ.get("PLANT_VERBOSE"):
        print(r.stdout + r.stderr)


def plant(name, expect, fs, secrets=("10000-11000",), pid=PID, allow=ALLOW, need=(), extra=(),
          trace=True):
    d = tempfile.mkdtemp(prefix="rta-noswap-")
    try:
        for rel, t in fs.items():
            os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
            open(os.path.join(d, rel), "w").write(t)
        ex = [x.replace("@D", d) for x in extra]
        report(name, expect, run(d, os.path.join(d, "st.json"), pid, secrets, allow, ex,
                                 os.path.join(d, "trace.txt") if trace else None),
               ((f"NODE /proc/{PID}/smaps",) if pid and "--smaps" not in ex else ())
               + tuple(need))
    finally:
        shutil.rmtree(d)


LOCKED = vma(0x8000, 0x10000, False) + vma(0x10000, 0x11000, True) + vma(0x11000, 0x20000, False)
plant("lock-then-input", "PASS", files(LOCKED), need=("secret 0x10000-0x11000: locked",
                                                     "order: secret 0x10000-0x11000 locked"))
plant("secret-page-not-locked", "FAIL", files(vma(0x8000, 0x20000, False)),
      need=("not VM_LOCKED",))
plant("secret-range-half-locked", "FAIL", files(LOCKED), secrets=("10000-12000",),
      need=("0x11000-0x20000 not VM_LOCKED",))
plant("secret-range-unmapped", "FAIL", files(vma(0x10000, 0x11000, True)),
      secrets=("10000-13000",), need=("not mapped",))
plant("two-secret-ranges-locked", "PASS",
      files(vma(0x10000, 0x11000, True) + vma(0x30000, 0x32000, True),
            trace=tr(LOCK, "mlock2(0x30000, 8192, 0) = 0", READ, SEAL)),
      secrets=("10000-11000", "30000-32000"))
plant("second-range-locked-after-input", "FAIL",
      files(vma(0x10000, 0x11000, True) + vma(0x30000, 0x32000, True),
            trace=tr(LOCK, READ, "mlock2(0x30000, 8192, 0) = 0", SEAL)),
      secrets=("10000-11000", "30000-32000"),
      need=("FAIL order: secret 0x30000-0x32000",))
plant("input-read-before-lock", "FAIL", files(LOCKED, trace=tr(READ, LOCK, SEAL)),
      need=("FAIL order: secret 0x10000-0x11000",))
plant("getrandom-before-lock", "FAIL",
      files(LOCKED, trace=tr("getrandom(\"\\x9a\"..., 32, 0) = 32", LOCK, READ, SEAL)),
      extra=("--input", "getrandom"), need=("FAIL order", "getrandom"))
plant("startup-getrandom-not-an-input", "PASS",
      files(LOCKED, trace=tr("getrandom(\"\\x9a\"..., 24, GRND_NONBLOCK) = 24", LOCK, READ,
                             SEAL)), need=("PASS order",))
plant("failed-mlock-does-not-count", "FAIL",
      files(LOCKED, trace=tr("mlock(0x10000, 4096) = -1 EAGAIN (Resource temporarily "
                             "unavailable)", READ, LOCK, SEAL)), need=("FAIL order",))
plant("munlock-before-seal", "FAIL",
      files(LOCKED, trace=tr(LOCK, READ, "munlock(0x10000, 4096) = 0", LOCK, SEAL)),
      need=("munlock of secret 0x10000-0x11000 before the seal",))
plant("munmap-secret-before-seal", "FAIL",
      files(LOCKED, trace=tr(LOCK, READ, "munmap(0xf000, 8192) = 0", SEAL)),
      need=("munmap of secret",))
plant("munmap-elsewhere-ok", "PASS",
      files(LOCKED, trace=tr(LOCK, READ, "munmap(0x40000, 8192) = 0", SEAL)))
plant("munlockall-before-seal", "FAIL",
      files(LOCKED, trace=tr(LOCK, READ, "munlockall() = 0", SEAL)), need=("munlockall",))
plant("fork-before-seal", "FAIL", files(LOCKED, trace=tr(LOCK, READ, FORK, SEAL)),
      need=("clone without CLONE_VM before the seal",))
plant("fork-unfinished-before-seal", "FAIL", files(LOCKED, trace=tr(LOCK, READ,
      "clone(child_stack=NULL, flags=SIGCHLD <unfinished ...>", SEAL)), need=("clone without",))
plant("thread-before-seal-ok", "PASS", files(LOCKED, trace=tr(LOCK, READ,
      "clone3({flags=CLONE_VM|CLONE_FS|CLONE_THREAD, exit_signal=0}, 88) = 78", SEAL)))
plant("fork-before-lock-ok", "PASS", files(LOCKED, trace=tr(FORK, LOCK, READ, SEAL)))
plant("no-input-in-trace", "FAIL", files(LOCKED, trace=tr(LOCK, SEAL)),
      need=("no secret input syscall",))
plant("input-other-path-only", "FAIL",
      files(LOCKED, trace=tr("read(3</etc/passwd>, \"\"..., 32) = 32", LOCK, SEAL)),
      need=("no secret input syscall",))
plant("no-trace", "FAIL", files(LOCKED), trace=False, need=("needs --trace",))
plant("total-locked-over-bound", "FAIL", files(vma(0x10000, 0x10000 + (9 << 20), True)),
      need=("need <= 8388608",))
plant("core-dump-possible", "FAIL", files(LOCKED, dump_limit="unlimited"),
      need=("RLIMIT_CORE soft unlimited",))
for sc in ("229", "215", "214", "221"):   # munlock, munmap, brk, execve
    plant(f"allowlist-has-{sc}", "FAIL", files(LOCKED), allow=ALLOW + "," + sc,
          need=(f"NO, [{sc}]",))
plant("no-filter-allow", "FAIL", files(LOCKED), allow=None, need=("needs --filter-allow",))
plant("no-secret-declared", "FAIL", files(LOCKED), secrets=(), need=("needs --secret",))
plant("no-pid", "FAIL", files(LOCKED), pid=None, need=("needs --pid",))
plant("smaps-missing", "FAIL",
      {k: v for k, v in files(LOCKED).items() if not k.endswith("smaps")})
plant("secret-from-run-record", "PASS",
      {**files(LOCKED), "run.rec": f"PID {PID}\nBASE 0x10000\nSECRET 10010-10fe0\n"},
      secrets=(),
      extra=("--secret-from", "@D/run.rec"), need=("secret 0x10000-0x11000: locked",))
plant("run-record-other-pid", "FAIL",
      {**files(LOCKED), "run.rec": "PID 999\nSECRET 10000-11000\n"}, secrets=(),
      extra=("--secret-from", "@D/run.rec"), need=("FAIL run record",))
plant("trace-from-other-pid", "FAIL",
      files(LOCKED, trace=TRACE.replace(f"{PID} ", "999 ")), need=("FAIL the trace is this run",))
plant("recorded-smaps-other-pid", "FAIL",
      {**files(LOCKED), "rec.smaps": "PID 999\n" + LOCKED}, extra=("--smaps", "@D/rec.smaps"),
      need=("FAIL recorded smaps",))
plant("recorded-smaps-this-pid", "PASS",
      {**files(LOCKED), "rec.smaps": f"PID {PID}\n" + LOCKED}, extra=("--smaps", "@D/rec.smaps"))
STK = vma(0xfff0000, 0xfff8000, True, "[stack]")
plant("lock-stack-locked", "PASS",
      files(LOCKED + STK, trace=tr(LOCK, "mlock(0xfff4000, 16384) = 0", READ, SEAL)),
      extra=("--lock-stack",), need=("secret 0xfff0000-0xfff8000: locked",))
plant("lock-stack-not-locked", "FAIL",
      files(LOCKED + vma(0xfff0000, 0xfff8000, False, "[stack]")), extra=("--lock-stack",),
      need=("0xfff0000-0xfff8000 not VM_LOCKED",))

CHILD = r'''
import ctypes, mmap, os, resource, sys, time
mode, d = sys.argv[1], sys.argv[2]
libc = ctypes.CDLL(None, use_errno=True)
m = mmap.mmap(-1, 4 * 4096)
b = ctypes.addressof(ctypes.c_char.from_buffer(m))
resource.setrlimit(resource.RLIMIT_CORE, (0, resource.RLIM_INFINITY))
def key():
    fd = os.open(os.path.join(d, "key.bin"), os.O_RDONLY)
    m[4096:4096 + 32] = os.read(fd, 32).ljust(32, b"\0")
    os.close(fd)
if mode == "late":
    key()
if mode != "none":
    libc.mlock2(ctypes.c_void_p(b + 4096), 8192, 0)
if mode != "late":
    key()
if mode == "unlock":
    libc.munlock(ctypes.c_void_p(b + 4096), 4096)
    libc.mlock2(ctypes.c_void_p(b + 4096), 4096, 0)
open(os.path.join(d, "smaps.rec"), "w").write("PID %d\n" % os.getpid()
                                               + open("/proc/self/smaps").read())
if mode.startswith("nodump"):
    libc.prctl(4, 0, 0, 0, 0)
print(os.getpid(), "%x-%x" % (b + 4096, b + 3 * 4096), flush=True)
time.sleep(60)
'''


def real(name, expect, mode, need, record=False):
    d = tempfile.mkdtemp(prefix="rta-noswap-real-")
    open(os.path.join(d, "key.bin"), "wb").write(os.urandom(32))
    p = subprocess.Popen(["strace", "-f", "-y", "-o", os.path.join(d, "trace.txt"),
                          sys.executable, "-I", "-c", CHILD, mode, d], stdout=subprocess.PIPE,
                         text=True)
    pid = None
    try:
        pid, r = p.stdout.readline().split()
        extra = ("--smaps", os.path.join(d, "smaps.rec")) if record else ()
        report(name, expect, run("/", os.path.join(d, "st.json"), int(pid), (r,), ALLOW, extra,
                                 os.path.join(d, "trace.txt"), (os.path.join(d, "key.bin"),)),
               need)
    finally:
        if pid:
            os.kill(int(pid), signal.SIGKILL)
        p.wait(timeout=30)
        shutil.rmtree(d)


if (os.path.exists("/proc/self/smaps") and ME != 0 and shutil.which("strace")
        and subprocess.run(["strace", "-o", "/dev/null", "true"], capture_output=True)
        .returncode == 0):
    real("real-lock-then-read", "PASS", "early", (": locked", "PASS order"))
    real("real-read-then-lock", "FAIL", "late", ("FAIL order",))
    real("real-munlock-before-seal", "FAIL", "unlock", ("munlock of secret",))
    real("real-not-locked", "FAIL", "none", ("not VM_LOCKED",))
    real("real-nondumpable-live-unreadable", "FAIL", "nodump", ("unreadable (EACCES",))
    real("real-nondumpable-recorded-smaps", "PASS", "nodump-rec",
         (": locked", "non-dumpable: True", "PASS order"), record=True)
