#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""SECRET-NOSWAP, Linux instance (Doug D2382 option (a); replaces D-R1-MLOCK for base grade).
Generic meaning: from the moment a page of the deployment holds secret data (key/scalar buffers,
the card's Fc data objects) until the end of the run, that page is never written to swap or any
other persistent store by the deployment's own memory management: every secret-holding page is
locked in RAM, and the process writes no core dump. CONFIDENTIALITY ONLY: no correctness claim
rests on it (correctness does not need residency at base grade, D2382).
PROGRAM route, base tier, stock Linux (Doug D2373/D2377): the program mlock2()s ONLY its
secret-holding pages, within the stock RLIMIT_MEMLOCK (systemd DefaultLimitMEMLOCK 8 MiB), and
cannot undo it after the seal.
Check, with --pid PID (the deployment at the seal; without --pid FAIL):
  * the secret ranges are PER RUN (ASLR): --secret LO-HI (hex, half-open, repeatable) and/or
    --secret-from FILE (the run record's 'SECRET LO-HI' lines, e.g. the card's object bases),
    each rounded out to whole pages; none given is a FAIL. With --lock-stack the main [stack] VMA
    is a secret range too (the coarse option (B): stack copies of the key/scalar are
    covered);
  * every secret range lies entirely in VMAs whose VmFlags carry 'lo' (VM_LOCKED). The VMAs are
    read from
    --smaps FILE (a pre-dumpable probe point or the run record: /proc/PID/smaps is EACCES to a
    non-root reader after PR_SET_DUMPABLE 0, runtime-arch) or, without it, live; unreadable is a
    clear FAIL; no --secret is a FAIL;
  * the total 'Locked:' over all VMAs is at most --memlock-max BYTES (default 8388608, the stock
    limit: the program locks only what it must);
  * no core dump can be written: the process is non-dumpable (root-owned /proc/PID/status with a
    non-root euid) or its RLIMIT_CORE soft limit is 0 (/proc/PID/limits);
  * ORDER, from the run's syscall trace --trace FILE (strace -f -y; without it FAIL) (reviewer-2
    MED-1): every secret range is covered by successful mlock/mlock2 calls BEFORE the first
    syscall that brings secret material in: a read/pread64/readv/preadv/recvfrom/recvmsg on an
    fd whose path contains an --input PATH (the key input; repeatable), or, with --input
    getrandom (a profile whose secrets come from the kernel RNG), any getrandom (runtimes call
    getrandom at startup for hash seeds, so it is not an input by default). No such syscall in
    the trace is a FAIL (the input is not where the profile says). That the program
    writes no secret before that point is a PROGRAM FACT of the citing profile, not checked here;
  * from the lock to the seal (the first seccomp(SECCOMP_SET_MODE_FILTER / PR_SET_SECCOMP in the
    trace; without one, to the end of the trace) no munlockall, and no munlock / munmap / mremap
    overlapping a secret range (reviewer-2 LOW-2: covers a pre-dumpable --smaps
    reading);
  * in the same window no clone or clone3 without CLONE_VM (a fork): the child's copy of a locked
    page is not locked (mm/mmap.c:1806);
  * after the seal the program cannot undo the locking: the post-seal allowlist --filter-allow
    N,N,... (a profile parameter from the profile filter allowlist; without it FAIL) is a SUBSET of
    an explicit safe set with no memory-management or exec syscall (reviewer-2 LOW-1).
  * SAME RUN (reviewer-2 LOW, ASLR): the trace has lines from --pid (strace -f prefixes each
    line with its pid), and a recorded --smaps or --secret-from file carries a 'PID <pid>' line
    (the recorder writes it); a mismatch is a FAIL.
INFO only: /proc/swaps (with no swap configured the meaning holds trivially, but that is a host
setting, not this route).
ROOT/HOST TRUST: hibernation images, kdump/crash dumps, /dev/mem and other root readers write or
read RAM regardless of mlock.
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE --pid PID
       [--secret LO-HI]... [--secret-from FILE] [--lock-stack] [--smaps FILE]
       --trace FILE --input PATH... [--memlock-max BYTES] --filter-allow N,N,...
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed."""
import argparse, json, os, re, sys

# arm64 syscalls that cannot unlock, unmap, remap, move the break or replace the image
# (reviewer-2 LOW-1: a subset of an explicit safe set, not disjoint from a deny list)
POSTSEAL_SAFE = {
    17: "getcwd", 20: "epoll_create1", 21: "epoll_ctl", 22: "epoll_pwait", 25: "fcntl",
    29: "ioctl", 57: "close", 62: "lseek", 63: "read", 64: "write", 65: "readv", 66: "writev",
    67: "pread64", 68: "pwrite64", 73: "ppoll", 93: "exit", 94: "exit_group", 98: "futex",
    101: "nanosleep", 113: "clock_gettime", 115: "clock_nanosleep", 124: "sched_yield",
    129: "kill", 131: "tgkill", 134: "rt_sigaction", 135: "rt_sigprocmask", 139: "rt_sigreturn",
    165: "getrusage", 172: "getpid", 178: "gettid", 278: "getrandom"}
INPUT_SC = ("read", "pread64", "readv", "preadv", "preadv2", "recvfrom", "recvmsg", "recvmmsg")
PAGE = 4096
LINE = re.compile(r"^(?:\d+\s+)?(?:[\d:.]+\s+)?(\w+)\((.*)$")


def filter_allow(spec, cond):
    """The post-seal allowlist (--filter-allow N,N,..., from the profile filter allowlist) must be a
    subset of POSTSEAL_SAFE."""
    if spec is None:
        cond(False, "needs --filter-allow (the post-seal syscall allowlist)")
        return
    allow = {int(x) for x in spec.split(",") if x.strip()}
    out = sorted(allow - set(POSTSEAL_SAFE))
    cond(not out, f"post-seal allowlist ({len(allow)} syscalls) within the safe set (no "
                  f"memory-management or exec syscall): {'yes' if not out else f'NO, {out}'}")


def rng(r):
    lo, hi = (int(x, 16) for x in r.split("-"))
    return lo & ~(PAGE - 1), (hi + PAGE - 1) & ~(PAGE - 1)


def num(x):
    return int(x.strip(), 0)


def covered(lo, hi, ivs):
    p = lo
    for a, b in sorted(ivs):
        if a > p:
            break
        p = max(p, b)
    return p >= hi


def same_pid(path, pid, cond, what):
    ok = any(l.split() == ["PID", str(pid)] for l in open(path, errors="replace"))
    cond(ok, f"{what} {path} names this run (a 'PID {pid}' line)")


def trace_check(path, secrets, inputs, cond, stack=(), pid=None):
    """MED-1 order + LOW-2 lock-to-seal window, over an strace -f -y log."""
    locks, locked_all, first_in, seal = [], False, None, None
    lines = open(path, errors="replace").read().splitlines()
    print(f"INFO trace {len(lines)} lines")
    mine = sum(1 for l in lines if l.split(None, 1)[:1] == [str(pid)])
    cond(mine > 0, f"the trace is this run's: {mine} line(s) from pid {pid}")
    for n, l in enumerate(lines, 1):
        m = LINE.match(l)
        if not m:
            continue
        sc, rest = m.group(1), m.group(2)
        ok = re.search(r"\)\s+=\s+0\s*$", rest) is not None
        args = rest.split(",")
        if sc in ("mlock", "mlock2") and ok and len(args) >= 2:
            a, ln = num(args[0]), num(args[1].split(")")[0])
            locks.append((a & ~(PAGE - 1), (a + ln + PAGE - 1) & ~(PAGE - 1)))
        elif sc == "mlockall" and ok and "MCL_CURRENT" in rest:
            locked_all = True
        if first_in is None and ((sc == "getrandom" and "getrandom" in inputs) or (
                sc in INPUT_SC and any(f"<{p}" in args[0] for p in inputs
                                       if p != "getrandom"))):
            first_in = n
            for lo, hi in secrets:
                # the stack grows down after its lock: a lock reaching its top suffices here,
                # since the smaps reading shows the whole [stack] VMA VM_LOCKED (a partial
                # lock splits the VMA and leaves an unlocked lower part, which then FAILs)
                if (lo, hi) in stack:
                    lo = max([a for a, b in locks if a < hi <= b] or [lo])
                cond(locked_all or covered(lo, hi, locks),
                     f"order: secret {lo:#x}-{hi:#x} locked before the first secret input "
                     f"(trace line {n}: {sc})")
        if seal is None and (sc == "seccomp" and "SECCOMP_SET_MODE_FILTER" in rest
                             or sc == "prctl" and "PR_SET_SECCOMP" in rest):
            seal = n
        if seal is None and (locks or locked_all):
            if sc in ("clone", "clone3", "fork", "vfork") and "CLONE_VM" not in rest \
                    and not re.search(r"\)\s+=\s+-1\s", rest):
                cond(False, f"{sc} without CLONE_VM before the seal (trace line {n}): the child's "
                            "copy is not locked")
            if sc == "munlockall":
                cond(False, f"munlockall before the seal (trace line {n})")
            elif sc in ("munlock", "munmap", "mremap") and len(args) >= 2:
                a = num(args[0]); b = a + num(args[1].split(")")[0])
                hit = [f"{lo:#x}-{hi:#x}" for lo, hi in secrets if a < hi and b > lo]
                if hit:
                    cond(False, f"{sc} of secret {','.join(hit)} before the seal (line {n})")
    cond(first_in is not None, "the trace shows the secret input (a read on an --input path or "
                               "a getrandom)" if first_in else "no secret input syscall in the "
                               "trace (need --input PATH matching the key input, or --input "
                               "getrandom)")
    print(f"INFO seal at trace line {seal}" if seal else "INFO no seal in the trace: lock-to-"
          "seal window runs to its end")


def vmas(text):
    """[(lo, hi, locked_flag, locked_kb, name)] from smaps text."""
    out, cur = [], None
    for l in text.splitlines():
        m = re.match(r"^([0-9a-f]+)-([0-9a-f]+) ", l)
        if m:
            cur = [int(m.group(1), 16), int(m.group(2), 16), False, 0, l.split()[-1]]
            out.append(cur)
        elif cur is not None and l.startswith("VmFlags:"):
            cur[2] = "lo" in l.split()[1:]
        elif cur is not None and l.startswith("Locked:"):
            cur[3] = int(l.split()[1])
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--phase", choices=("pre", "exit"), required=True)
    ap.add_argument("--state", required=True)
    ap.add_argument("--pid", type=int)
    ap.add_argument("--secret", action="append", default=[])
    ap.add_argument("--secret-from")
    ap.add_argument("--lock-stack", action="store_true")
    ap.add_argument("--trace")
    ap.add_argument("--input", action="append", default=[])
    ap.add_argument("--smaps")
    ap.add_argument("--memlock-max", type=int, default=8 << 20)
    ap.add_argument("--filter-allow")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    fail = False

    def cond(ok, what):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what}")

    seen, secrets, stack = {}, [], []
    if a.pid is None:
        cond(False, "needs --pid (the deployment's process at the seal)")
    else:
        secrets = [rng(r) for r in a.secret]
        if a.secret_from:
            print(f"NODE {os.path.abspath(a.secret_from)}")
            same_pid(a.secret_from, a.pid, cond, "run record")
            secrets += [rng(l.split()[1]) for l in open(a.secret_from)
                        if l.startswith("SECRET ")]
        if a.smaps:
            src = os.path.abspath(a.smaps)
            print(f"NODE {src}")
            same_pid(src, a.pid, cond, "recorded smaps")
        else:
            src = os.path.join(root, f"proc/{a.pid}/smaps")
            print(f"NODE /proc/{a.pid}/smaps")
        try:
            vs = vmas(open(src).read())
        except PermissionError:
            vs = None
            cond(False, f"pid {a.pid}: {src} unreadable (EACCES: non-dumpable; give --smaps from "
                        "the pre-dumpable probe point or the run record)")
        if vs is not None and a.lock_stack:
            stk = [v for v in vs if v[4] == "[stack]"]
            cond(bool(stk), "--lock-stack: the [stack] VMA is in the reading")
            stack = [(v[0], v[1]) for v in stk]
            secrets += stack
        cond(bool(secrets), f"{len(secrets)} secret range(s) this run (page-rounded)" if secrets
             else "needs --secret / --secret-from / --lock-stack (this run's secret ranges)")
        if vs is not None:
            cond(bool(vs), f"pid {a.pid}: {len(vs)} VMA(s) in the smaps reading (need >= 1)")
            for lo, hi in secrets:
                cover, p, bad = sorted((v for v in vs if v[1] > lo and v[0] < hi)), lo, []
                for v in cover:
                    if v[0] > p:
                        break
                    if not v[2]:
                        bad.append(f"{v[0]:#x}-{v[1]:#x} not VM_LOCKED")
                    p = max(p, v[1])
                if p < hi:
                    bad.append(f"{p:#x}-{hi:#x} not mapped")
                cond(lo < hi and not bad, f"secret {lo:#x}-{hi:#x}: "
                                          + ("locked" if not bad else "; ".join(bad[:4])))
            tot = sum(v[3] for v in vs) * 1024
            seen["locked_bytes"] = tot
            cond(tot <= a.memlock_max, f"pid {a.pid}: total locked {tot} bytes (need <= "
                                       f"{a.memlock_max}: only the secret pages)")
        st_path = os.path.join(root, f"proc/{a.pid}/status")
        print(f"NODE /proc/{a.pid}/status")
        st = dict(l.split(":", 1) for l in open(st_path).read().splitlines() if ":" in l)
        euid, owner = int(st["Uid"].split()[1]), os.stat(st_path).st_uid
        nodump = owner == 0 and euid != 0
        dump_limit = None
        try:
            print(f"NODE /proc/{a.pid}/limits")
            for l in open(os.path.join(root, f"proc/{a.pid}/limits")):
                if l.startswith("Max core file size"):
                    dump_limit = l.split()[4]
        except OSError:
            pass
        cond(nodump or dump_limit == "0", f"pid {a.pid}: no core dump (non-dumpable: {nodump}; "
                                    f"RLIMIT_CORE soft {dump_limit}) (need one of them)")
    if a.trace is None:
        cond(False, "needs --trace (the run's strace -f -y log: lock-before-input order)")
    elif a.pid is not None:
        print(f"NODE {os.path.abspath(a.trace)}")
        trace_check(a.trace, secrets, a.input, cond, stack, a.pid)
    filter_allow(a.filter_allow, cond)
    try:
        sw = [l for l in open(os.path.join(root, "proc/swaps")).read().splitlines()[1:]
              if l.strip()]
        print(f"INFO swap devices: {len(sw)} (host setting; not this route)")
    except OSError:
        print("INFO /proc/swaps unreadable")
    if a.phase == "pre":
        json.dump(seen, open(a.state, "w"))
        print(f"STATE {json.dumps(seen)} -> {a.state}")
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
