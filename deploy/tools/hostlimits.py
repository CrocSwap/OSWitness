# SPDX-License-Identifier: Apache-2.0
"""Two questions that several host checks ask, answered in one place.

perf_refused:       does the kernel refuse every performance event to users without special rights?
shared_blocks_off:  does Linux form no large block of shared memory by itself?

Each returns lines (ok, text). Anything that can't be read or tried is an error or a FAIL, never a PASS."""
import ctypes, errno, glob, json, os, platform, re

PARANOID = "proc/sys/kernel/perf_event_paranoid"
THP = "sys/kernel/mm/transparent_hugepage"
CAP_SYS_ADMIN, CAP_PERFMON, NOBODY = 21, 38, 65534


def _open_counter():
    """In a child without rights: try to open a harmless counter of the child itself (software clock, user code only),
    once properly and once with no description at all (a null pointer). Returns what happened, as a dict."""
    number = {"aarch64": 241, "x86_64": 298}[platform.machine()]
    if os.geteuid() == 0:
        os.setgroups([]); os.setresgid(NOBODY, NOBODY, NOBODY); os.setresuid(NOBODY, NOBODY, NOBODY)
    status = dict(l.split(":", 1) for l in open("/proc/self/status").read().splitlines() if ":" in l)
    libc = ctypes.CDLL(None, use_errno=True)
    libc.syscall.restype = ctypes.c_long
    # perf_event_attr, 64 bytes: software event, task clock; disabled, exclude_kernel, exclude_hv
    attr = ctypes.create_string_buffer(64)
    ctypes.memmove(attr, (1).to_bytes(4, "little") + (64).to_bytes(4, "little") + (1).to_bytes(8, "little")
                   + bytes(24) + (1 | 1 << 5 | 1 << 6).to_bytes(8, "little"), 48)

    def attempt(pointer):
        ctypes.set_errno(0)
        fd = libc.syscall(ctypes.c_long(number), pointer, ctypes.c_long(0), ctypes.c_long(-1), ctypes.c_long(-1), ctypes.c_long(8))
        if fd >= 0:
            os.close(fd)
            return "opened"
        return errno.errorcode.get(ctypes.get_errno(), str(ctypes.get_errno()))

    return {"caps": int(status["CapEff"], 16), "seccomp": int(status["Seccomp"]), "counter": attempt(attr), "null": attempt(None)}


def perf_trial():
    """_open_counter in a child process, so that this process keeps its rights."""
    r, w = os.pipe()
    pid = os.fork()
    if pid == 0:
        try:
            os.close(r)
            os.write(w, json.dumps(_open_counter()).encode())
        finally:
            os._exit(0)
    os.close(w)
    with os.fdopen(r) as f:
        text = f.read()
    os.waitpid(pid, 0)
    return json.loads(text) if text else None


def perf_refused(root, planted=None):
    """The value 4 refuses every user only on a kernel with Ubuntu's addition (SECURITY_PERF_EVENTS_RESTRICT). The original
    Linux treats 4 like 2, and at 2 a user may record programs of their own. So: the value, and a trial that the kernel obeys it.
    That kernel refuses before it reads the description of the event (kernel/events/core.c, perf_event_open). So it answers
    EACCES to a null pointer too. A security module that refuses the event itself comes later: there a null pointer gives EFAULT.
    planted: the result of the trial as JSON, for planted roots only. A planted root without it fails."""
    print(f"NODE /{PARANOID}")
    value = int(open(os.path.join(root, PARANOID)).read().split()[0])
    out = [(value >= 4, f"perf_event_paranoid = {value} (need >= 4)")]
    if os.path.samefile(root, "/"):
        if planted is not None:
            raise ValueError("--perf-trial is for planted roots only")
        t = perf_trial()
    else:
        t = json.loads(planted) if planted is not None else None
    if t is None:
        return out + [(False, "trial: no counter could be tried, so nothing shows that the kernel obeys the value")]
    out.append((not t["caps"] >> CAP_PERFMON & 1 and not t["caps"] >> CAP_SYS_ADMIN & 1, "trial: ran without CAP_PERFMON and CAP_SYS_ADMIN"))
    out.append((t["seccomp"] == 0, f"trial: ran without a system call filter of its own (Seccomp {t['seccomp']}, need 0)"))
    out.append((t["counter"] == "EACCES", f"trial: a harmless counter of one's own process: {t['counter']} (need EACCES)"))
    out.append((t["null"] == "EACCES", f"trial: refused before the kernel reads the request: {t['null']} (need EACCES)"))
    return out


def selected(root, rel):
    print(f"NODE /{rel}")
    t = open(os.path.join(root, rel)).read()
    m = re.findall(r"\[([a-z_]+)\]", t)
    if len(m) != 1:
        raise ValueError(f"/{rel}: no single selected value in {t.strip()!r}")
    return m[0]


def shared_blocks_off(root):
    """Large blocks of shared memory (tmpfs, memfd, shared anonymous): the main switch, one switch for each size, and the
    mounts that this process sees. NOT covered: a process that maps the memory and calls madvise(MADV_COLLAPSE); only the
    main value 'deny' stops that (mm/shmem.c, shmem_huge_global_enabled). Returns the lines and the values read.
    The list of mounts is no NODE line: its file times change with each reader."""
    seen, out = {}, []
    main = seen["shmem_enabled"] = selected(root, f"{THP}/shmem_enabled")
    out.append((main in ("never", "deny"), f"transparent_hugepage/shmem_enabled = [{main}] (need [never] or [deny])"))
    for p in sorted(glob.glob(os.path.join(root, THP, "hugepages-*kB", "shmem_enabled"))):
        size = p.split("/")[-2]
        v = seen[f"{size}/shmem"] = selected(root, os.path.relpath(p, root))
        out.append((v in ("never", "inherit"), f"{size}/shmem_enabled = [{v}] (need [never] or [inherit])"))
    huge = []
    for l in open(os.path.join(root, "proc/self/mounts")).read().splitlines():
        _, where, kind, options = l.split(" ")[:4]
        huge += [f"{where} {o}" for o in options.split(",") if kind == "tmpfs" and o.startswith("huge=") and o != "huge=never"]
    seen["huge mounts"] = huge
    out.append((not huge, f"tmpfs mounts with huge=: {', '.join(huge) or 'none'} (need none)"))
    return out, seen
