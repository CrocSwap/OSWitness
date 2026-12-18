#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Deploy gate (Doug D2300 design, D2306 build, D2307 rule-4 yes): runs, for one deployment profile, every
constraint the composite profile requires, before the launch and again at exit, and keeps the run
record. Enforcing (D527): the launch wrapper (launch.sh) does not exec the deployment unless 'pre' says
PASS, and the run record's verdict is the 'exit' verdict.
usage: python3 -I deploy-gate.py --profile P --phase pre|seal|exit --record DIR [--root /] [--os linux]
                                 [--image PATH (pre)] [--pid PID (seal)]
PARAMETERS AND THE SEAL PHASE (Doug D2451, R3 P1b): tools/deploy-params.tsv (profile, constraint, arg, value) gives a
required check its arguments. Values may name $IMAGE (the --image given at pre, kept in pre.json), $PID (the
deployment's PID, given only at seal) and @facts:Program.NAME (the static facts value). An arg '@phases' (value a
subset of pre,seal,exit; default pre,exit) says in which phases the gate runs the check; an arg row whose value
names $PID is passed only at seal. Any value that cannot be resolved (no --image at pre, no --pid at seal, an
unknown fact) FAILs the check closed.
  seal: (needs pre.json PASS) run by the LAUNCHER once the deployment is sealed, with --pid: every check whose
        @phases has seal runs with --phase pre --state DIR/<id>.seal.state; writes DIR/seal.json, DIR/seal.verdict.
        The launcher must stop the deployment unless it says PASS (rc-run.sh, d2403-user.sh: exit 7).
  exit additionally FAILs if the profile has a seal-phase check and DIR/seal.verdict is not PASS (the seal phase
        did not run, or failed); a check whose @phases omits exit is then not re-run at exit.
  pre:  run each required check with --phase pre --state DIR/<id>.state; snapshot the metadata (mode,
        uid, gid, POSIX ACL, mtime, ctime) of every node the check declares on a 'NODE <path>' line (and
        only those); a policy check that declares no node FAILs (reviewer-2 MED-1: an empty snapshot
        would watch nothing); write DIR/pre.json and DIR/pre.verdict. VERDICT PASS only if every check passed.
  exit: (needs DIR/pre.json) the same checks with --phase exit; a node whose metadata changed during the
        run FAILs it (reviewer-2 MED-3: a chmod or ACL change mid-run is not invisible); a check verdict
        INVALID makes the run INVALID; write DIR/exit.json and DIR/verdict (PASS|FAIL|INVALID).
An assumption in a profile is listed (ASSUMED), not checked. Unknown profile, a policy without an
instance for --os, a missing pre record, or any error: VERDICT FAIL. rc 0 iff VERDICT PASS.
Residuals, both directions (reviewer-2 MED-1, LOW-2): (1) a kernel that re-instantiates a procfs/sysfs
inode may move its ctime: a false FAIL (safe side); (2) procfs/sysfs need NOT move ctime or mtime on a
VALUE write (a sysctl write, a cpufreq store): the snapshot catches chmod/chown/ACL changes and removal,
while value changes are caught only by each check's exit-phase re-read, so a value toggled and restored
between pre and exit is NOT detected. The honest mid-run guard for sysctls is the exit re-read plus this
stated limit."""
import argparse, json, os, re, subprocess, sys, time

from pathlib import Path
import runpy
LIB = Path(__file__).resolve().parents[1]
catalog = runpy.run_path(str(LIB / "tools/catalog.py"))


def tsv(TOOLS, name):
    rows = [l.split("\t") for l in open(os.path.join(TOOLS, name), encoding="utf-8").read().splitlines()]
    return rows[1:]


def meta(p):
    st = os.stat(p)
    try:
        acl = os.getxattr(p, "system.posix_acl_access").hex()
    except OSError:
        acl = ""
    return [st.st_mode, st.st_uid, st.st_gid, acl, st.st_mtime_ns, st.st_ctime_ns]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--program-root", type=Path, default=Path(os.environ.get("DEPLOY_PROGRAM_ROOT", ".")))
    ap.add_argument("--profile", required=True)
    ap.add_argument("--phase", choices=("pre", "seal", "exit"), required=True)
    ap.add_argument("--image")
    ap.add_argument("--pid", type=int)
    ap.add_argument("--record", required=True)
    ap.add_argument("--root", default="/")
    ap.add_argument("--os", default="linux")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    os.makedirs(a.record, exist_ok=True)
    import uuid
    record = Path(a.record)
    if a.phase == "pre":
        if any(record.iterdir()):
            raise SystemExit("deployment record must be empty")
        with (record / "pre.nonce").open("x") as out:
            out.write(str(uuid.uuid4()) + "\n")
    nonce = (record / "pre.nonce").read_text().strip()
    if not nonce or os.environ.get("RTA_GATE_NONCE", nonce) != nonce and a.phase != "pre":
        raise SystemExit("wrong launch nonce")
    program = a.program_root.resolve()
    binding = dict(nonce=nonce, program=str(program), profile=a.profile, root=root, os=a.os,
                   library=(LIB / "lock.tsv").read_text(), inputs=(program/"tools/lock.tsv").read_text())
    import hashlib
    for key in ("library", "inputs"):
        binding[key] = hashlib.sha256(binding[key].encode()).hexdigest()
    with (record / (a.phase + ".started")).open("x"):
        pass
    TOOLS = program / "tools"
    check = runpy.run_path(str(LIB / "tools/registry.py"))["check"]
    errors = check(LIB, False, program)
    if errors:
        raise SystemExit("\n".join(errors))
    rows, profiles, *_ = catalog["resolve"](LIB, program)
    reg = {r[0]: r for r in rows}
    req = [c for p, c, _ in profiles if p == a.profile]
    if not req:
        raise SystemExit(f"profile {a.profile!r} requires nothing or does not exist")
    prm = {}
    for p_, c_, arg, val in (tsv(TOOLS, "deploy-params.tsv") if os.path.exists(os.path.join(TOOLS, "deploy-params.tsv")) else []):
        if p_ == a.profile:
            prm.setdefault(c_, []).append((arg, val))
    phases = {c: set(dict(prm.get(c, [])).get("@phases", "pre,exit").split(",")) for c in req}
    pre = None
    if a.phase in ("seal", "exit"):
        pre = json.load(open(os.path.join(a.record, "pre.json")))
        if pre.get("binding") != binding or pre.get("verdict") != "PASS":
            raise SystemExit("wrong deployment or failed pre")
        if pre.get("profile") != a.profile:
            raise SystemExit("pre.json is for another profile")
        if a.phase == "seal" and pre.get("verdict") != "PASS":
            raise SystemExit("seal phase without a PASS pre record")
    if a.phase == "seal" and a.pid is None:
        raise SystemExit("seal phase needs --pid (the deployment's PID)")
    image = a.image if a.phase == "pre" else (pre or {}).get("image")
    facts = {}

    def fact(k):   # read only when a parameter names @facts (a profile without one needs no facts file)
        namespace, _, name = k.partition(".")
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", namespace) or not name:
            return None
        if namespace not in facts:
            facts[namespace] = {}
            for l in open(os.path.join(TOOLS, "facts", namespace.lower()+".tsv"), encoding="utf-8").read().splitlines()[1:]:
                f = l.split("\t")
                if len(f) > 1: facts[namespace][f[0]] = f[1]
        return facts[namespace].get(name)

    def args_for(cid):
        """The check's arguments in this phase, or a string saying why one cannot be resolved (fail closed)."""
        out = []
        for arg, val in prm.get(cid, []):
            if arg.startswith("@"):
                continue
            if "$PID" in val and a.phase != "seal":
                continue
            v = val
            if "$IMAGE" in v:
                if not image: return f"{arg} needs $IMAGE, but no --image was given at pre"
                v = v.replace("$IMAGE", os.path.abspath(image))
            if "$PID" in v:
                v = v.replace("$PID", str(a.pid))
            for fk in re.findall(r"@facts:([\w.]+)", v):
                if fact(fk) is None: return f"{arg} names unknown fact {fk}"
                v = v.replace("@facts:" + fk, fact(fk))
            out += [arg, v]
        return out
    rec, verdict = {"binding": binding, "profile": a.profile, "phase": a.phase, "time": time.time(), "checks": {}}, "PASS"
    if a.phase == "pre":
        rec["image"] = os.path.abspath(a.image) if a.image else None
    if a.phase == "seal":
        rec["pid"] = a.pid
    if a.phase == "exit" and any("seal" in phases[c] for c in req):
        sv = os.path.join(a.record, "seal.verdict")
        sok = os.path.exists(sv) and open(sv).read().strip() == "PASS"
        seal = json.loads((record / "seal.json").read_text()) if (record / "seal.json").exists() else {}
        sok = sok and seal.get("phase") == "seal" and seal.get("binding") == binding and seal.get("verdict") == "PASS"
        print(f"{'PASS' if sok else 'FAIL'} seal phase recorded PASS (the profile has seal-phase checks)")
        if not sok:
            verdict = "FAIL"
    for cid in req:
        cid_, kind, _, _, inst, row, status = reg[cid][:7]   # D2461 P2: columns 8-9 (tier, satisfier) are registry-only
        if kind == "assumption":
            print(f"ASSUMED {cid} (row {row})")
            continue
        if a.phase not in phases[cid]:
            print(f"SKIP {cid}: not run in phase {a.phase} (@phases {','.join(sorted(phases[cid]))})")
            continue
        paths = dict(i.split("=", 1) for i in inst.split(","))
        if a.os not in paths:
            raise SystemExit(f"{cid}: no {a.os} instance")
        chk = str((program if kind == "program-gate" else LIB) / paths[a.os])
        t0 = time.time()
        extra = args_for(cid)
        if isinstance(extra, str):
            print(f"FAIL {cid} ({status}): parameter: {extra}")
            rec["checks"][cid] = {"verdict": "FAIL", "param": extra}
            verdict = "FAIL"
            continue
        state = os.path.join(os.path.abspath(a.record), f"{cid}.seal.state" if a.phase == "seal" else f"{cid}.state")
        r = subprocess.run([sys.executable, "-I", chk, "--root", root, "--phase", "pre" if a.phase == "seal" else a.phase,
                            "--state", state] + extra, capture_output=True, text=True, timeout=120)
        lines = r.stdout.splitlines()
        v = ([l.split()[1] for l in lines if l.startswith("VERDICT ")] or ["FAIL"])[-1]
        if r.returncode != 0 and v == "PASS":
            v = "FAIL"
        nodes = sorted({l[5:].strip() for l in lines if l.startswith("NODE /")})
        snap = {n: meta(os.path.join(root, n.lstrip("/"))) for n in nodes if os.path.exists(os.path.join(root, n.lstrip("/")))}
        moved = []
        if not nodes:
            moved.append("the check declares no NODE: nothing would be watched (reviewer-2 MED-1)")
        if pre is not None and a.phase == "exit" and "pre" in phases[cid]:
            before = pre["checks"].get(cid)
            if before is None:
                moved.append("no pre record for this check")
            else:
                for n, m in before["snap"].items():
                    now = snap.get(n) or (meta(os.path.join(root, n.lstrip("/"))) if os.path.exists(os.path.join(root, n.lstrip("/"))) else None)
                    if now != m:
                        moved.append(f"{n} metadata changed during the run" if now else f"{n} vanished during the run")
        if moved:
            v = "FAIL"
        rec["checks"][cid] = {"verdict": v, "rc": r.returncode, "status": status, "secs": round(time.time() - t0, 3),
                              "lines": lines, "snap": snap, "moved": moved}
        print(f"{v} {cid} ({status}) {time.time() - t0:.2f} s" + "".join(f"\n  MOVED {m}" for m in moved))
        if v == "FAIL":
            verdict = "FAIL"
        elif v == "INVALID" and verdict == "PASS":
            verdict = "INVALID"
        elif v != "PASS" and v != "INVALID":
            verdict = "FAIL"
    if a.phase in ("pre", "seal") and verdict == "INVALID":
        verdict = "FAIL"
    rec["verdict"] = verdict
    json.dump(rec, open(os.path.join(a.record, f"{a.phase}.json"), "w"), indent=1)
    if a.phase in ("pre", "seal"):
        open(os.path.join(a.record, f"{a.phase}.verdict"), "w").write(verdict + "\n")
    if a.phase == "exit":
        open(os.path.join(a.record, "verdict"), "w").write(verdict + "\n")
    print(f"VERDICT {verdict}")
    sys.exit(0 if verdict == "PASS" else 1)


if __name__ == "__main__":
    try:
        main()
    except SystemExit as e:
        if e.code not in (0, 1, None):
            print(f"ERROR {e.code}")
            print("VERDICT FAIL")
            sys.exit(1)
        raise
    except Exception as e:  # fail closed
        print(f"ERROR {type(e).__name__}: {e}")
        print("VERDICT FAIL")
        sys.exit(1)
