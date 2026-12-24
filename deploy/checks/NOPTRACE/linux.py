#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""NOPTRACE, Linux instance: premise row D-NOPTRACE (D2311 L2, note v5.10: '(a) no tracer or
cross-process access (observers.tracer = false; ptrace_scope; TracerPid 0; root trust). (c)
non-dumpable before the seal'), NOPERF shape.
HOST, at launch AND at exit, unchanged: Yama is present and kernel.yama.ptrace_scope >= 1 (1: a
non-root tracer may attach only to its own descendants; with the deployment non-dumpable and in the
initial user namespace no non-root process can newly attach, and ptrace, process_vm_readv and the
OPEN of /proc/PID/mem share that access check; 2/3 are stricter). NOT SEEN by this check: a
/proc/PID/mem file opened before the seal, and a PR_SET_PTRACER exception set before exec (LAUNCHCFG clears
it). CAP_SYS_PTRACE holders (root) are the row's 'root trust'.
WHY ptrace_scope IS PART OF THE BASE FORM (reviewer-2 MED 18:55Z, reverting b63bdf03): between
exec and the deployment's own PR_SET_DUMPABLE(0) the process IS dumpable (exec of a readable
non-setuid file gives SUID_DUMP_USER, LAUNCHCFG's dumpable0); at scope 0 any same-uid process
could attach in that window, modify registers or memory and detach before the seal, and TracerPid
0 at the seal would not see it. Scope >= 1 leaves only the launch chain (the launcher's ancestors)
able to attach in the window; that launcher chain (launch.sh -> rc-run.sh's bash -> launchcfg,
the deployment harness) is TRUSTED for the whole run (runtime-arch LOW; a file it opened in the
window still writes after the seal). It is STOCK (Doug
D2373/D2377), cited from upstream sources: security/yama/yama_lsm.c defaults ptrace_scope to
YAMA_SCOPE_RELATIONAL (1) when Yama is built in, and Ubuntu's procps ships
/etc/sysctl.d/10-ptrace.conf with kernel.yama.ptrace_scope = 1 (GB10's values, CONFIG_SECURITY_YAMA=y
with yama in CONFIG_LSM and scope 1, corroborate only: GB10 is a vendor image).
PER PROCESS, --pid PID (the deployment at the seal, the run record; without --pid the check FAILs
closed: the tracer and dumpable facts are per process):
  * every thread (/proc/PID/task/*/status) reports TracerPid 0;
  * the process is non-dumpable, read from /proc: a non-dumpable task's /proc/PID files are owned
    by root (task_dump_owner), a dumpable one's by its euid. So the status file's owner must be 0
    while the process's euid (status 'Uid:' 2nd field) is not 0; a root deployment cannot be told
    apart and FAILs closed;
  * the process is in the initial user namespace: /proc/PID/uid_map (readable by everyone, also for
    a non-dumpable process) is the identity on all 2^32-1 ids. In a namespace that an ordinary user
    created, that user holds CAP_SYS_PTRACE over the process and can attach after the seal. An
    ordinary user cannot write an identity map of that size.
(c) PROGRAM, after the seal (reviewer-2 MED-1: each per-process fact can be undone by the process
itself: PR_SET_DUMPABLE 1 or PR_SET_PTRACER ANY (prctl 167), PTRACE_TRACEME (ptrace 117), an exec
resetting dumpability (execve 221, execveat 281)): none of these four syscalls is in the
deployment's post-seal allowlist, --filter-allow N,N,... (a profile parameter from the static
facts, the profile filter allowlist); every thread is under a filter (Seccomp 2).
Without --filter-allow the check FAILs.
ROOT TRUST (reviewer-2 LOW-1): ptrace_scope is read at launch and exit; a transient root change
between the two, and any CAP_SYS_PTRACE holder, are the row's root trust.
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE [--pid PID ...]
       [--filter-allow N,N,...]
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed."""
import argparse, glob, json, os, sys

POSTSEAL_DENY = (117, 167, 221, 281)   # arm64: ptrace, prctl, execve, execveat


def filter_allow(spec, deny, cond, why):
    """The deployment's post-seal syscall allowlist (--filter-allow N,N,..., a profile parameter
    taken from the static facts, e.g. the profile filter allowlist): none of `deny` may be in it."""
    if spec is None:
        cond(False, f"needs --filter-allow (the post-seal syscall allowlist): {why}")
        return
    allow = {int(x) for x in spec.split(",") if x.strip()}
    hit = sorted(n for n in deny if n in allow)
    cond(not hit, f"post-seal allowlist ({len(allow)} syscalls) excludes {sorted(deny)}: "
                  f"{'yes' if not hit else f'NO, allows {hit}'} ({why})")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--phase", choices=("pre", "exit"), required=True)
    ap.add_argument("--state", required=True)
    ap.add_argument("--pid", type=int, action="append", default=[])
    ap.add_argument("--filter-allow")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    fail = False

    def cond(ok, what):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what}")

    def node(rel):
        print(f"NODE /{rel}")
        return os.path.join(root, rel)

    scope = int(open(node("proc/sys/kernel/yama/ptrace_scope")).read().split()[0])
    cond(scope >= 1, f"kernel.yama.ptrace_scope = {scope} (need >= 1)")
    cond(bool(a.pid), f"per-process check of {len(a.pid)} process(es)" if a.pid else
         "the tracer and dumpable facts need --pid (the deployment's process at the seal)")
    for pid in a.pid:
        st_path = node(f"proc/{pid}/status")
        st = dict(l.split(":", 1) for l in open(st_path).read().splitlines() if ":" in l)
        euid = int(st["Uid"].split()[1])
        owner = os.stat(st_path).st_uid
        cond(owner == 0 and euid != 0,
             f"pid {pid} non-dumpable: /proc/{pid}/status owner {owner}, euid {euid} (need owner 0 "
             f"and euid != 0; " + ("root deployment: cannot tell, fail closed)" if euid == 0 else
                                   "dumpable)" if owner == euid else "unexpected owner)"))
        um = open(node(f"proc/{pid}/uid_map")).read().split()
        cond(um == ["0", "0", "4294967295"], f"pid {pid}: uid_map {um[:6]} (need 0 0 4294967295: "
                                             "the initial user namespace)")
        tasks = sorted(glob.glob(os.path.join(root, f"proc/{pid}/task/*/status")))
        cond(bool(tasks), f"pid {pid}: {len(tasks)} thread(s) (need >= 1)")
        for t in tasks:
            tid = t.split("/")[-2]
            ts = dict(l.split(":", 1) for l in open(node(f"proc/{pid}/task/{tid}/status")).read()
                      .splitlines() if ":" in l)
            tp = ts.get("TracerPid", "<missing>").strip()
            cond(tp == "0", f"pid {pid} tid {tid}: TracerPid {tp} (need 0)")
            sc = ts.get("Seccomp", "<missing>").strip()
            cond(sc == "2", f"pid {pid} tid {tid}: Seccomp {sc} (need 2: under the post-seal filter)")
    filter_allow(a.filter_allow, POSTSEAL_DENY, cond, "no PR_SET_DUMPABLE/PR_SET_PTRACER, "
                 "PTRACE_TRACEME or exec after the seal")
    seen = {"ptrace_scope": scope}
    if a.phase == "pre":
        json.dump(seen, open(a.state, "w"))
        print(f"STATE {json.dumps(seen)} -> {a.state}")
    else:
        before = json.load(open(a.state))
        cond(before == seen, f"ptrace_scope launch {before['ptrace_scope']} -> exit {scope} "
                             f"(need unchanged)")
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
