# SPDX-License-Identifier: Apache-2.0
"""Shared permission model for the *-READ-PRIV deployment constraints (D2300 NOTE-v2 §2.4).
A node is EXPOSED when some principal outside the trusted uid set T can read it, judged from its
metadata, never from whether a read by the checking user happens to succeed:
  owner not in T with the owner read bit; the group read bit with a group member not in T (from
  <etc>/group members and <etc>/passwd primary gids); the other read bit; a POSIX ACL (xattr
  system.posix_acl_access) USER/GROUP entry granting read through the mask to a principal not in T.
For a directory the read or search bit counts. Conservative: ancestor search bits are not used
to clear a node (a node may be reported exposed although unreachable, never the reverse)."""
import os, re, stat, struct


def principals(etc):
    """(uid -> name, gid -> set of member uids) from <etc>/passwd and <etc>/group."""
    users, byname, groups = {}, {}, {}
    for l in open(os.path.join(etc, "passwd"), encoding="utf-8", errors="replace"):
        f = l.rstrip("\n").split(":")
        if len(f) >= 4 and f[2].isdigit() and f[3].isdigit():
            users[int(f[2])] = f[0]
            byname[f[0]] = int(f[2])
            groups.setdefault(int(f[3]), set()).add(int(f[2]))
    for l in open(os.path.join(etc, "group"), encoding="utf-8", errors="replace"):
        f = l.rstrip("\n").split(":")
        if len(f) >= 4 and f[2].isdigit():
            s = groups.setdefault(int(f[2]), set())
            for m in filter(None, f[3].split(",")):
                # an unknown member name is a principal we cannot place: treat it as untrusted
                s.add(byname.get(m, -1))
    return users, groups


def acl(path):
    """POSIX access ACL entries [(tag, perm, id)], or [] when the node has none."""
    try:
        b = os.getxattr(path, "system.posix_acl_access")
    except OSError:
        return []
    if len(b) < 4 or struct.unpack_from("<I", b)[0] != 2:
        return [(-1, 7, -1)]  # unparseable: fail closed (an unknown grant)
    return [struct.unpack_from("<HHI", b, o) for o in range(4, len(b) - 7, 8)]


def exposed(path, T, groups):
    """A reason string when a principal outside T can read path, else None."""
    st = os.stat(path)
    rbit = lambda m: m & (stat.S_IRUSR | stat.S_IXUSR) if stat.S_ISDIR(st.st_mode) else m & stat.S_IRUSR
    m = st.st_mode
    if st.st_uid not in T and rbit(m):
        return f"owner uid {st.st_uid} not trusted, mode {stat.filemode(m)}"
    if rbit(m << 3) and any(u not in T for u in groups.get(st.st_gid, set())):
        return f"group gid {st.st_gid} has an untrusted member, mode {stat.filemode(m)}"
    if rbit(m << 6):
        return f"other can read, mode {stat.filemode(m)}"
    ents = acl(path)
    mask = next((p for t, p, _ in ents if t == 0x10), 7)
    for t, p, i in ents:
        if t == -1:
            return "unparseable ACL"
        if t == 2 and p & mask & 4 and i not in T:
            return f"ACL grants read to uid {i}"
        if t == 8 and p & mask & 4 and any(u not in T for u in groups.get(i, {-1})):
            return f"ACL grants read to gid {i} with an untrusted member"
    return None


# --- P2b (reviewer-2 MED-2): grants that let a principal outside T read regardless of node modes ---
ROOT_EQUIV_GROUPS = ("sudo", "admin", "wheel", "docker", "lxd", "incus-admin", "libvirt", "disk")
READ_CAPS = {1: "CAP_DAC_OVERRIDE", 2: "CAP_DAC_READ_SEARCH", 21: "CAP_SYS_ADMIN", 38: "CAP_PERFMON"}
FCAP_DIRS = ("bin", "sbin", "usr/bin", "usr/sbin", "usr/local/bin", "usr/local/sbin", "usr/libexec")


def _members(etc, name):
    """uids of group `name` (explicit members + primary gid), or None if no such group."""
    byname, prim, gid, mem = {}, {}, None, []
    for l in open(os.path.join(etc, "passwd"), encoding="utf-8", errors="replace"):
        f = l.rstrip("\n").split(":")
        if len(f) >= 4 and f[2].isdigit() and f[3].isdigit():
            byname[f[0]] = int(f[2])
            prim.setdefault(int(f[3]), set()).add(int(f[2]))
    for l in open(os.path.join(etc, "group"), encoding="utf-8", errors="replace"):
        f = l.rstrip("\n").split(":")
        if len(f) >= 4 and f[0] == name and f[2].isdigit():
            gid, mem = int(f[2]), [m for m in f[3].split(",") if m]
    if gid is None:
        return None
    return {byname.get(m, -1) for m in mem} | prim.get(gid, set()), mem


def fcap_bits(b):
    """Permitted capability bits of a security.capability xattr (vfs_cap_data rev 1/2/3)."""
    magic = struct.unpack_from("<I", b)[0]
    rev = magic & 0xFF000000
    lo = struct.unpack_from("<I", b, 4)[0]
    hi = struct.unpack_from("<I", b, 12)[0] if rev in (0x02000000, 0x03000000) and len(b) >= 16 else 0
    return lo | hi << 32


def grants(root, etc, T, groups, fcap_override=None):
    """[(ok: bool, kind, what, reason)] for every grant that bypasses node modes. Unknown = not ok."""
    out = []
    # (1) root-equivalent groups and sudoers
    for g in ROOT_EQUIV_GROUPS:
        m = _members(etc, g)
        if m is None:
            continue
        bad = sorted(u for u in m[0] if u not in T)
        out.append((not bad, "rootequiv", f"group {g}",
                    f"untrusted members uid {bad} ({','.join(m[1]) or 'primary-gid only'})" if bad else "trusted members only"))
    for sp in [os.path.join(etc, "sudoers")] + sorted(glob_files(os.path.join(etc, "sudoers.d"))):
        if not os.path.exists(sp):
            continue
        try:
            text = open(sp, encoding="utf-8", errors="replace").read()
        except OSError:
            out.append((False, "rootequiv", "/" + os.path.relpath(sp, root),
                        "UNKNOWN: not readable by the checking user (the deploy gate runs as root)"))
            continue
        users, _ = principals(etc)
        byname = {v: k for k, v in users.items()}
        for l in text.splitlines():
            l = l.split("#", 1)[0].strip()
            mm = re.match(r"^([A-Za-z_][\w.-]*)\s+\S+\s*=", l)
            if mm and mm.group(1) not in ("Defaults", "Cmnd_Alias", "User_Alias", "Host_Alias", "Runas_Alias"):
                u = byname.get(mm.group(1), -1)
                out.append((u in T, "rootequiv", f"sudoers user {mm.group(1)}",
                            "trusted" if u in T else f"uid {u} not trusted ({os.path.relpath(sp, root)})"))
            mg = re.match(r"^%([A-Za-z_][\w.-]*)\s+\S+\s*=", l)
            if mg:
                m = _members(etc, mg.group(1))
                bad = sorted(u for u in (m[0] if m else {-1}) if u not in T)
                out.append((not bad, "rootequiv", f"sudoers group %{mg.group(1)}",
                            f"untrusted members uid {bad}" if bad else "trusted members only"))
    # (2) file capabilities granting a read-bypass capability to a binary an untrusted principal can run
    for d in FCAP_DIRS:
        for p in glob_files(os.path.join(root, d)):
            rel = os.path.relpath(p, root)
            if fcap_override is not None:
                hx = fcap_override.get(rel)
                b = bytes.fromhex(hx) if hx else None
            else:
                try:
                    b = os.getxattr(p, "security.capability", follow_symlinks=False)
                except OSError:
                    b = None
            if not b:
                continue
            caps = [n for i, n in READ_CAPS.items() if fcap_bits(b) >> i & 1]
            if caps and _execable(p, T, groups):
                out.append((False, "fcap", "/" + rel, f"{'+'.join(caps)} on a binary an untrusted principal can run"))
    # (3) running processes of untrusted uids holding a read-bypass capability
    unread = 0
    for st in glob_files(os.path.join(root, "proc"), r"[0-9]+", "status"):
        try:
            kv = dict(l.split(":", 1) for l in open(st, errors="replace").read().splitlines() if ":" in l)
        except OSError:
            unread += 1
            continue
        uids = {int(x) for x in kv.get("Uid", "").split()}
        if uids <= T:
            continue
        held = 0
        for k in ("CapEff", "CapPrm", "CapAmb"):
            held |= int(kv.get(k, "0").strip() or "0", 16)
        caps = [n for i, n in READ_CAPS.items() if held >> i & 1]
        if caps:
            out.append((False, "proccap", "/" + os.path.relpath(os.path.dirname(st), root),
                        f"uid {sorted(uids - T)} holds {'+'.join(caps)} ({kv.get('Name', '?').strip()})"))
    if unread:
        out.append((False, "proccap", "/proc", f"UNKNOWN: {unread} process status files unreadable"))
    return out


def _execable(p, T, groups):
    st = os.stat(p)
    m = st.st_mode
    return bool((st.st_uid not in T and m & stat.S_IXUSR) or
                (m & stat.S_IXGRP and any(u not in T for u in groups.get(st.st_gid, set()))) or m & stat.S_IXOTH)


def glob_files(d, name_re=None, leaf=None):
    """Regular files directly in d (or d/<name matching name_re>/<leaf>); [] if d is missing."""
    try:
        names = os.listdir(d)
    except OSError:
        return []
    out = []
    for n in names:
        if name_re is not None:
            if re.fullmatch(name_re, n) and os.path.isfile(os.path.join(d, n, leaf)):
                out.append(os.path.join(d, n, leaf))
        elif os.path.isfile(os.path.join(d, n)) and not os.path.islink(os.path.join(d, n)):
            out.append(os.path.join(d, n))
    return out
