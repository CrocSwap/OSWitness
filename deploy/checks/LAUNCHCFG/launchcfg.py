#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""LAUNCHCFG (D2311 L3; premise row D-LAUNCHSTATE, class (a)): the deployment's launch
configuration (OSWitness Deploy.LaunchConfig, instance v1LaunchCfg), enforced by the launcher on the
process that becomes the deployment and READ BACK immediately before exec; the exec happens in
this same process (no fork), so the deployment's pid is the launcher's pid.
Fields, as LaunchConfig names them:
  argv            execve(CMD, [CMD, ARG...]); no PATH lookup (v1: [path], no ARG);
  env             EXACTLY the --env NAME=VALUE pairs given on the command line, nothing inherited
                  (v1: env [], so no --env);
  openFds         exactly 0, 1, 2 (each open; every fd >= 3 closed);
  rlimits         each --rlimit RES=SOFT:HARD set and read back (v1: STACK=8388608:unlimited);
  inheritedMask   blocked-signal mask empty (/proc/self/status SigBlk 0);
  inheritedIgnored no signal at SIG_IGN (SigIgn 0; an ignored signal survives exec: a bash '&' job
                  without job control ignores SIGINT/SIGQUIT, SigIgn 0x6, measured on GB10);
  files           v1 [] (ld.so reads nothing): CMD has no PT_INTERP, unless --interp-ok;
  dumpable0       v1 true: exec leaves SUID_DUMP_USER when CMD is readable by the caller, has no
                  setuid/setgid bit and no file capabilities, and the caller's real and effective
                  ids agree (fs/exec.c would_dump/begin_new_exec); these are read back;
  filters0        v1 []: no inherited seccomp filter (/proc/self/status Seccomp 0).
Not fields of LaunchConfig, for NOPTRACE:
  userns          the initial user namespace (/proc/self/uid_map is the identity on all ids);
  ptracer         no PR_SET_PTRACER exception: it would survive the exec, so the launcher clears it
                  (it cannot be read back; EINVAL means no Yama, which NOPTRACE refuses).
KEY PATH (Doug D2410, the deployed route): with --key-file PATH (no --key-fd) the key file's path
is a command-line ARGUMENT of the deployment (PATH must be one of ARG...; the path is not secret)
and the program opens and reads it itself after its preinit locks, into the locked arena, and
closes it before the seal. The launcher opens PATH only to check it (O_RDONLY|O_NOFOLLOW|
O_NONBLOCK, close-on-exec, closed again before the image fd is opened, so openFds stays 0, 1, 2)
with the same identity, permission, filesystem and size checks as below, and records the identity.
Every ancestor directory of PATH must be owned by the launching uid or root and not writable by
group/other unless sticky (reviewer-2 LOW-2: no other uid can substitute the file between this
check and the program's open). That the program's later open finds the same dev/ino is a v3
program fact (it fstat()s its fd and
compares with the run record), not checked here.
KEY FD (Doug D2406; D2410: an alternative only if the path route is impossible in the Lean
runtime): with --key-fd K --key-file PATH the launcher opens PATH O_RDONLY at fd K
(K >= 3, NOT close-on-exec), the one extra fd the deployment inherits; the program reads its key
from K only after its preinit locks (SECRET-NOSWAP F3) and closes K before the seal. Read back:
fd K is open, inheritable and refers to PATH (same st_dev/st_ino as a fresh stat of PATH), PATH is
a regular file owned by the launching uid with no group/other permission bits and no setuid/setgid
bit, on an ALLOWLISTED disk filesystem, ext4, xfs or btrfs (fstatfs f_type; reviewer-2 MED-1:
tmpfs page cache is swap-backed, so an at-rest key there could reach swap whatever the program
locks; LOW-3: an allowlist, since overlayfs/FUSE over tmpfs report their own f_type),
and, with --key-size N, exactly N bytes (LOW-2). The open is O_NONBLOCK, so a FIFO or device at
PATH fails closed instead of hanging (LOW-1). The record line carries the key file's IDENTITY (path,
dev, ino, mode, uid, size, fs type), never its contents; openFds is then exactly 0, 1, 2 and K.
footprint0/syncLocs0 are read off the launch state (A-F7 declared data), not set here.
IMAGE IDENTITY (reviewer-2 LOW-1): CMD is opened ONCE (O_RDONLY, close-on-exec); the SHA-256 is
taken over that fd and must equal --sha WANT when given; the stat, capability and PT_INTERP checks
read the same fd, and the exec is execveat(fd, AT_EMPTY_PATH) of that fd, so no path swap between
check and exec. NOT DAX (D-LINUXMAP (iv), runtime-arch/reviewer-2): statx(fd) must REPORT the
DAX attribute (STATX_ATTR_DAX in stx_attributes_mask; reviewer-2 MED-1: an unreported bit is no
evidence, so it fails closed) and must not set it (a DAX image maps device pages directly,
outside the page-cache facts the card assumes); the record says 'dax 0 (reported)'.
PLANT HOOKS (reviewer-2 LOW-1): --skip and --fake-statx-* forge launch-time facts, so a run that
uses any of them writes 'LAUNCHCFG PLANT-HOOK <names> PASS ...', which never matches the
deploy's '^LAUNCHCFG PASS pid' wait (rc-run.sh): a hooked launch cannot pass as a deployment.
The record line carries the sha and EVERY rlimit (reviewer-2 LOW-2: the ones not
set are inherited; the run record shows what the deployment got).
On success prints 'LAUNCHCFG PASS ...' (the record line) to stderr and execs; on any mismatch
prints 'LAUNCHCFG FAIL ...' and exits 6 without exec. With --record FILE the line is also
appended to FILE (the run record; opened and closed after the read-back, before the exec, so no fd
leaks into the deployment).
usage: python3 -I launchcfg.py [--record FILE] [--sha HEX] [--env NAME=VALUE]...
       [--rlimit RES=SOFT:HARD]... [--interp-ok] [[--key-fd K] --key-file PATH [--key-size N]]
       [--skip env|mask|ign|fds|rlimit|keyinh]
       -- /abs/path/CMD [ARG...]
--skip STEP (plants only): leave one step out; the read-back must then refuse the exec.
--fake-statx-attr HEX / --fake-statx-mask HEX (plants only): use HEX as the image's statx
stx_attributes / stx_attributes_mask (no DAX filesystem on GB10)."""
import ctypes, errno, fcntl, hashlib, os, resource, signal, stat, struct, sys

RES = {"STACK": resource.RLIMIT_STACK, "NOFILE": resource.RLIMIT_NOFILE,
       "CORE": resource.RLIMIT_CORE, "AS": resource.RLIMIT_AS, "DATA": resource.RLIMIT_DATA,
       "MEMLOCK": resource.RLIMIT_MEMLOCK, "NPROC": resource.RLIMIT_NPROC,
       "CPU": resource.RLIMIT_CPU, "FSIZE": resource.RLIMIT_FSIZE}
INF = resource.RLIM_INFINITY


def lim(v):
    return INF if v in ("unlimited", "inf") else int(v)


def has_interp(fd, path):
    b = os.pread(fd, 1 << 16, 0)
    if b[:4] != b"\x7fELF" or b[4] != 2 or b[5] != 1:
        raise ValueError(f"{path}: not a 64-bit little-endian ELF")
    phoff, = struct.unpack_from("<Q", b, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", b, 0x36)
    return any(struct.unpack_from("<I", b, phoff + i * phentsize)[0] == 3 for i in range(phnum))


def enforce(env, rl, skip):
    if skip != "env":
        os.environ.clear()
        os.environ.update(env)
    if skip != "rlimit":
        for r, (s, h) in rl.items():
            resource.setrlimit(RES[r], (s, h))
    if skip != "mask":
        signal.pthread_sigmask(signal.SIG_SETMASK, [])
    if skip != "ign":
        for s in range(1, signal.NSIG):
            if s in (signal.SIGKILL, signal.SIGSTOP):
                continue
            try:
                signal.signal(s, signal.SIG_DFL)
            except (OSError, ValueError):
                pass  # signal numbers the runtime reserves (glibc's RT 32/33)
    if skip != "fds":
        os.closerange(3, 1 << 20)
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.prctl(0x59616D61, 0, 0, 0, 0) != 0 and ctypes.get_errno() != errno.EINVAL:
        raise OSError(ctypes.get_errno(), "PR_SET_PTRACER 0")


def sha_fd(fd):
    h, off = hashlib.sha256(), 0
    while True:
        b = os.pread(fd, 1 << 20, off)
        if not b:
            return h.hexdigest()
        h.update(b)
        off += len(b)


KEY_FS = {0xEF53: "ext4", 0x58465342: "xfs", 0x9123683E: "btrfs"}    # allowlist (LOW-3)
FS_NAME = {0x01021994: "tmpfs", 0x858458F6: "ramfs", 0x794C7630: "overlayfs",
           0x65735546: "fuse"}


def fs_type(fd):
    """f_type of fstatfs(fd) (struct statfs starts with a long f_type on Linux 64-bit)."""
    buf = ctypes.create_string_buffer(256)
    libc = ctypes.CDLL(None, use_errno=True)
    if libc.fstatfs(fd, buf) != 0:
        raise OSError(ctypes.get_errno(), "fstatfs")
    return struct.unpack_from("<q", buf.raw, 0)[0] & 0xFFFFFFFF


def dir_check(kpath, bad):
    """Ancestors of the key path: owner launcher-uid or root; group/other-writable only if
    sticky (then another uid cannot replace our file)."""
    if os.path.realpath(kpath) != kpath:     # reviewer-2 LOW-3: no symlinked ancestor
        bad.append(f"key path {kpath} is not canonical (realpath {os.path.realpath(kpath)}): "
                   "a symlinked ancestor could be retargeted")
    d = os.path.dirname(kpath)
    while True:
        st = os.stat(d)
        if st.st_uid not in (os.geteuid(), 0):
            bad.append(f"key path ancestor {d} owned by uid {st.st_uid} (need the launching uid "
                       "or root)")
        if st.st_mode & 0o022 and not st.st_mode & stat.S_ISVTX:
            bad.append(f"key path ancestor {d} mode {stat.S_IMODE(st.st_mode):04o} is group/other-"
                       "writable without the sticky bit")
        if d == "/":
            return
        d = os.path.dirname(d)


def key_check(kfd, kpath, bad, ksize=None, inherit=True):
    """Read back the key fd (inherit: the deployment's fd K; else the launcher's own check fd for
    the path route): open, the declared file, owner-only, allowlisted fs. Returns the identity
    string for the record (no contents)."""
    try:
        ks = os.fstat(kfd)
    except OSError as e:
        bad.append(f"key fd {kfd} not open: {e}")
        return None
    if inherit and fcntl.fcntl(kfd, fcntl.F_GETFD) & fcntl.FD_CLOEXEC:
        bad.append(f"key fd {kfd} is close-on-exec (the deployment would not inherit it)")
    if (fcntl.fcntl(kfd, fcntl.F_GETFL) & os.O_ACCMODE) != os.O_RDONLY:
        bad.append(f"key fd {kfd} is not O_RDONLY")
    ps = os.stat(kpath)
    if (ps.st_dev, ps.st_ino) != (ks.st_dev, ks.st_ino):
        bad.append(f"key fd {kfd} is not {kpath} (dev/ino differ)")
    if not stat.S_ISREG(ks.st_mode):
        bad.append(f"key file {kpath} is not a regular file")
    if ks.st_uid != os.geteuid():
        bad.append(f"key file {kpath} owned by uid {ks.st_uid}, not the launching uid "
                   f"{os.geteuid()}")
    if ks.st_mode & 0o077:
        bad.append(f"key file {kpath} mode {stat.S_IMODE(ks.st_mode):04o} has group/other bits "
                   "(need 0400 or 0600)")
    if ks.st_mode & (stat.S_ISUID | stat.S_ISGID):
        bad.append(f"key file {kpath} has a setuid/setgid bit")
    dir_check(kpath, bad)
    ft = fs_type(kfd)
    if ft not in KEY_FS:
        bad.append(f"key file {kpath} is on {FS_NAME.get(ft, 'an unlisted fs')} (f_type {ft:#x}), "
                   "not ext4/xfs/btrfs: its page cache may be swap-backed, outside the program's "
                   "locks")
    if ksize is not None and ks.st_size != ksize:
        bad.append(f"key file {kpath} is {ks.st_size} bytes (need --key-size {ksize})")
    return (f"{f'keyfd {kfd} keyfile' if inherit else 'keypath'} {kpath} dev {ks.st_dev} "
            f"ino {ks.st_ino} "
            f"mode {stat.S_IMODE(ks.st_mode):04o} uid {ks.st_uid} size {ks.st_size} "
            f"fstype {ft:#x}")


STATX_ATTR_DAX = 0x00200000


def statx_attr(fd):
    """(stx_attributes, stx_attributes_mask) of fd via statx(2) (no Python wrapper).
    struct statx: attributes u64 at 8, attributes_mask u64 at 0x38."""
    nr = {"aarch64": 291, "x86_64": 332}[os.uname().machine]
    buf = ctypes.create_string_buffer(256)
    libc = ctypes.CDLL(None, use_errno=True)
    # AT_EMPTY_PATH 0x1000, mask STATX_BASIC_STATS 0x7ff
    if libc.syscall(nr, fd, b"", 0x1000, 0x7FF, buf) != 0:
        raise OSError(ctypes.get_errno(), "statx")
    return struct.unpack_from("<Q", buf.raw, 8)[0], struct.unpack_from("<Q", buf.raw, 0x38)[0]


def check(cmd, fd, env, rl, interp_ok, want, kfd=None, fake_attr=None, fake_mask=None):
    bad = []
    if dict(os.environ) != env:
        bad.append(f"environment {sorted(os.environ)[:6]} != declared {sorted(env)}")
    st = dict(l.split(":", 1) for l in open("/proc/self/status").read().splitlines() if ":" in l)
    blk, ign = int(st["SigBlk"].strip(), 16), int(st["SigIgn"].strip(), 16)
    if blk:
        bad.append(f"SigBlk = {blk:#x} (need 0)")
    if ign:
        bad.append(f"SigIgn = {ign:#x} (need 0)")
    if st["Seccomp"].strip() != "0":
        bad.append(f"Seccomp = {st['Seccomp'].strip()} (need 0: no inherited filter)")
    um = open("/proc/self/uid_map").read().split()
    if um != ["0", "0", "4294967295"]:
        bad.append(f"uid_map {um[:6]} (need 0 0 4294967295: the initial user namespace)")
    fds = sorted(int(f) for f in os.listdir("/proc/self/fd"))
    fds = [f for f in fds if os.path.exists(f"/proc/self/fd/{f}")]  # drop listdir's own fd
    want_fds = sorted([0, 1, 2, fd] + ([kfd] if kfd is not None else []))
    if fds != want_fds or not fcntl.fcntl(fd, fcntl.F_GETFD) & fcntl.FD_CLOEXEC:
        bad.append(f"open fds {fds[:8]} (need exactly [0, 1, 2]"
                   f"{f' + the key fd {kfd}' if kfd is not None else ''}"
                   f" + the close-on-exec image fd {fd})")
    for r, need in rl.items():
        got = resource.getrlimit(RES[r])
        if got != need:
            bad.append(f"RLIMIT_{r} = {got} (need {need})")
    s = os.fstat(fd)          # readable by the caller: the O_RDONLY open succeeded
    if not stat.S_ISREG(s.st_mode):
        bad.append(f"{cmd} is not a regular file")
    if s.st_mode & (stat.S_ISUID | stat.S_ISGID):
        bad.append(f"{cmd} has a setuid/setgid bit")
    sha = sha_fd(fd)
    if want is not None and sha != want:
        bad.append(f"{cmd} sha256 {sha} != --sha {want}")
    try:
        os.getxattr(fd, "security.capability")
        bad.append(f"{cmd} has file capabilities")
    except OSError:
        pass
    if os.getresuid()[:2] != (os.getuid(),) * 2 or os.getresgid()[:2] != (os.getgid(),) * 2:
        bad.append("real and effective ids differ")
    attr, amask = statx_attr(fd)
    if fake_attr is not None:
        attr = fake_attr
    if fake_mask is not None:
        amask = fake_mask
    if not amask & STATX_ATTR_DAX:
        bad.append(f"{cmd}: filesystem does not report DAX (stx_attributes_mask {amask:#x}); "
                   "cannot establish not-DAX")
    elif attr & STATX_ATTR_DAX:
        bad.append(f"{cmd} is DAX (statx STATX_ATTR_DAX): device pages mapped directly")
    check.dax = "dax 0 (reported)"
    if not interp_ok and has_interp(fd, cmd):
        bad.append(f"{cmd} has PT_INTERP (files [] needs a static executable)")
    return bad, sha


def main():
    a = sys.argv[1:]
    env, rl, skip, interp_ok, record, want = {}, {}, None, False, None, None
    kfd, kpath, ksize, fake_attr, fake_mask = None, None, None, None, None
    while a and a[0] != "--":
        if a[0] == "--env" and len(a) > 1 and "=" in a[1]:
            k, v = a[1].split("=", 1)
            env[k] = v
            a = a[2:]
        elif a[0] == "--rlimit" and len(a) > 1 and "=" in a[1] and a[1].split("=")[0] in RES:
            r, sh = a[1].split("=", 1)
            s, h = sh.split(":")
            rl[r] = (lim(s), lim(h))
            a = a[2:]
        elif a[0] == "--record" and len(a) > 1:
            record, a = a[1], a[2:]
        elif a[0] == "--sha" and len(a) > 1:
            want, a = a[1].lower(), a[2:]
        elif a[0] == "--key-fd" and len(a) > 1 and a[1].isdigit():
            kfd, a = int(a[1]), a[2:]
        elif a[0] == "--fake-statx-attr" and len(a) > 1:
            fake_attr, a = int(a[1], 16), a[2:]
        elif a[0] == "--fake-statx-mask" and len(a) > 1:
            fake_mask, a = int(a[1], 16), a[2:]
        elif a[0] == "--key-size" and len(a) > 1 and a[1].isdigit():
            ksize, a = int(a[1]), a[2:]
        elif a[0] == "--key-file" and len(a) > 1:
            kpath, a = a[1], a[2:]
        elif a[0] == "--interp-ok":
            interp_ok, a = True, a[1:]
        elif a[0] == "--skip" and len(a) > 1 and a[1] in ("env", "mask", "ign", "fds", "rlimit",
                                                          "keyinh"):
            skip, a = a[1], a[2:]
        else:
            break
    if (a[:1] != ["--"] or len(a) < 2 or not os.path.isabs(a[1])
            or (kfd is not None and kpath is None) or (kfd is not None and kfd < 3)
            or (kpath is not None and not os.path.isabs(kpath))
            or (ksize is not None and kpath is None)):
        print(__doc__.split("usage: ")[1].split("\n--skip")[0], file=sys.stderr)
        sys.exit(2)
    cmd = a[1]
    enforce(env, rl, skip)
    sha, kid = None, None
    try:
        if kfd is not None:      # placed before the image fd, so the image fd cannot take K
            k0 = os.open(kpath, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW | os.O_NONBLOCK)
            os.set_blocking(k0, True)    # O_NONBLOCK only for the open (a FIFO fails closed)
            if k0 != kfd:
                os.dup2(k0, kfd, inheritable=(skip != "keyinh"))
                os.close(k0)
            elif skip != "keyinh":
                os.set_inheritable(kfd, True)
        pre = []
        if kpath is not None and kfd is None:    # D2410 path route: check, close, pass as ARG
            k0 = os.open(kpath, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW | os.O_NONBLOCK)
            try:
                kid = key_check(k0, kpath, pre, ksize, inherit=False)
            finally:
                os.close(k0)
            if kpath not in a[2:]:
                pre.append(f"key path {kpath} is not an argument of the deployment {a[1:]}")
        fd = os.open(cmd, os.O_RDONLY | os.O_CLOEXEC)
        bad, sha = check(cmd, fd, env, rl, interp_ok, want, kfd, fake_attr, fake_mask)
        bad = pre + bad
        if kfd is not None:
            kid = key_check(kfd, kpath, bad, ksize)
    except PermissionError as e:
        bad = [f"{cmd} not readable by the caller (exec would clear dumpable): {e}"]
    except Exception as e:  # fail closed
        bad = [f"{type(e).__name__}: {e}"]
    allrl = {k: resource.getrlimit(v) for k, v in sorted(RES.items())}
    hooks = [n for n, v in (("skip", skip), ("fake-statx-attr", fake_attr),
                            ("fake-statx-mask", fake_mask)) if v is not None]
    tag = f"LAUNCHCFG PLANT-HOOK {','.join(hooks)}" if hooks else "LAUNCHCFG"
    line = (f"{tag} FAIL " + "; ".join(bad) if bad else
            f"{tag} PASS pid {os.getpid()} sha256 {sha} argv {a[1:]} env {sorted(env)} "
            f"fds [0, 1, 2{f', {kfd}' if kfd is not None else ''}] rlimits {allrl} SigBlk 0 "
            f"SigIgn 0 Seccomp 0 dumpable-at-exec {getattr(check, 'dax', 'dax ?')}"
            f"{f' {kid}' if kid else ''} userns initial ptracer cleared")
    print(line, file=sys.stderr)
    if record:
        try:
            with open(record, "a") as f:
                f.write(line + "\n")
        except OSError as e:
            print(f"LAUNCHCFG FAIL record {record}: {e}", file=sys.stderr)
            sys.exit(6)
    if bad:
        sys.exit(6)
    os.execve(fd, a[1:], env)    # execveat(fd, "", AT_EMPTY_PATH): the image that was checked


if __name__ == "__main__":
    main()
