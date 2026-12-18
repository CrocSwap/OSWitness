#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D2501. Validate OSWitness deploy/ and optionally a consumer's profile extensions."""
from pathlib import Path
import runpy
import argparse, os, re, subprocess, sys, time

GRADES = ("CT0", "CT-T", "CT-P", "functional")
KINDS = ("policy", "assumption", "launcher", "claim-condition", "program-gate")
TIERS = ("base", "elevated")
SATISFIERS = ("stock", "program", "root", "operational")
OSES = ("linux",)
ID = re.compile(r"[A-Z][A-Z0-9-]*")


def tsv(path, n):
    rows = [l.split("\t") for l in open(path, encoding="utf-8").read().splitlines()]
    if not rows or len(rows[0]) != n:
        raise ValueError(f"{path}: header must have {n} columns")
    for i, r in enumerate(rows[1:], 2):
        if len(r) != n:
            raise ValueError(f"{path}:{i}: {len(r)} columns, want {n}")
    return rows[1:]



resolve = runpy.run_path(str(Path(__file__).with_name("catalog.py")))["resolve"]

def check(root, plants=True, program=None):
    bad = []
    root = Path(root).resolve()
    t = Path(program).resolve() / "tools" if program else root / "tools"
    try:
        reg, prof, tiers, rows, prog_of, dprog, locked = resolve(root, program)
        prem = {r[0]: r[1] for r in rows}
        plevel = {r[0]: r[7] for r in rows}
    except (OSError, ValueError) as e:
        return [f"registry unreadable: {e}"]
    if len({(p,c) for p,c,_ in prof}) != len(prof):
        bad.append("duplicate profile entry")
    ids = [r[0] for r in reg]
    for d in sorted({i for i in ids if ids.count(i) > 1}):
        bad.append(f"{d}: duplicate id")
    pairs = {(p, c) for p, c, _ in prof}
    for p, c, _ in prof:
        if c not in ids:
            bad.append(f"deploy-profiles.tsv: profile {p} requires unknown constraint {c}")
    checks = []
    # Doug D2373 (D2461 P2): entry tier + satisfier, profile tier
    ptier = {}
    for p, tr, _ in tiers:
        if p in ptier: bad.append(f"deploy-tiers.tsv: profile {p} has two tiers")
        if tr not in TIERS: bad.append(f"deploy-tiers.tsv: profile {p} tier {tr!r} not in {TIERS}")
        ptier[p] = tr
    for p in sorted({p for p, _, _ in prof} - set(ptier)): bad.append(f"deploy-profiles.tsv: profile {p} has no tier in deploy-tiers.tsv")
    for p in sorted(set(ptier) - {p for p, _, _ in prof}): bad.append(f"deploy-tiers.tsv: profile {p} is not a deploy-profiles.tsv profile")
    etier = {r[0]: r[7] for r in reg}
    for p, c, _ in prof:
        if ptier.get(p) == "base" and etier.get(c) == "elevated":
            bad.append(f"deploy-profiles.tsv: base profile {p} requires elevated entry {c} (D2373: root only for elevated)")
    for cid, kind, generic, grades, inst, row, status, tier, sat in reg:
        w = f"{cid}:"
        local = kind == "program-gate"
        base = t.parent if local else root
        folder = "tools/program-gates" if local else "checks"
        if tier not in TIERS:
            bad.append(f"{w} tier {tier!r} not in {TIERS}")
        if kind in ("assumption", "claim-condition"):
            if sat != "-": bad.append(f"{w} an {kind} has no host fact, so satisfier must be '-' (got {sat!r})")
        else:
            ss = sat.split(",")
            if not sat or sat == "-" or any(x not in SATISFIERS for x in ss) or len(set(ss)) != len(ss):
                bad.append(f"{w} satisfier {sat!r} not a comma list from {SATISFIERS}")
            elif tier == "base" and "root" in ss:
                bad.append(f"{w} base tier with satisfier root (D2373: root only for elevated)")
            elif tier == "elevated" and "root" not in ss:
                bad.append(f"{w} elevated tier without satisfier root (an entry nobody needs root for is base)")
        if not ID.fullmatch(cid):
            bad.append(f"{w} bad id")
        if kind not in KINDS:
            bad.append(f"{w} kind {kind!r} not in {KINDS}")
        if not generic.strip() or generic == "-":
            bad.append(f"{w} empty generic meaning")
        gs = grades.split(",")
        if not grades or any(g not in GRADES for g in gs):
            bad.append(f"{w} grades {grades!r} not a comma list from {GRADES}")
        if kind == "assumption":
            if inst != "-":
                bad.append(f"{w} an assumption has no host check (instances must be '-')")
            if prem.get(row) != "model-premise" and plevel.get(row) != "chip":
                bad.append(f"{w} an assumption must name its premises.tsv model-premise row or a chip-level row (got {row!r})")
        elif kind in ("policy", "program-gate"):
            if kind == "program-gate":   # boss D2493: scoped to one program, never a library entry
                g = prog_of.get(row)
                if g is None:
                    bad.append(f"{w} a program-gate must cite a program-set row (got {row!r})")
                if status != f"cited:{row}":
                    bad.append(f"{w} a program-gate's status is cited:<its row> (got {status!r})")
                for p, c in sorted(pairs):
                    if c == cid and g is not None and dprog.get(p) != g:
                        bad.append(f"{w} profile {p} requires it but deploys {dprog.get(p, 'no listed program')!r}, not {g!r} (tools/deploy-programs.tsv)")
            if inst == "-":
                bad.append(f"{w} a {kind} needs at least one OS instance")
            else:
                for it in inst.split(","):
                    m = re.fullmatch(rf"([a-z0-9]+)=({folder}/([A-Z][A-Z0-9-]*)/([a-z0-9]+)\.py)", it)
                    if not m or m.group(1) != m.group(4) or m.group(3) != cid or m.group(1) not in OSES:
                        bad.append(f"{w} bad instance {it!r} (want <os>=checks/{cid}/<os>.py, os in {OSES})")
                        continue
                    path = m.group(2)
                    if not os.path.isfile(os.path.join(base, path)):
                        bad.append(f"{w} check {path} missing")
                    elif local and path not in locked:
                        bad.append(f"{w} check {path} is not lock-listed")
                    pl = os.path.join(os.path.dirname(path), "plants.py")
                    if not os.path.isfile(os.path.join(base, pl)):
                        bad.append(f"{w} {pl} missing")
                    elif local and pl not in locked:
                        bad.append(f"{w} {pl} is not lock-listed")
                    else:
                        checks.append((cid, base / pl))
        elif kind == "launcher":  # D2311 L3 (runtime-arch 18:40Z): a launcher helper, no --phase check
            m = re.fullmatch(r"launcher=(checks/([A-Z][A-Z0-9-]*)/[a-z0-9]+\.py)", inst)
            if not m or m.group(2) != cid:
                bad.append(f"{w} bad instance {inst!r} (want launcher=checks/{cid}/<name>.py)")
            else:
                n0 = len(bad)
                for path in (m.group(1), os.path.join(os.path.dirname(m.group(1)), "plants.py")):
                    if not os.path.isfile(os.path.join(base, path)):
                        bad.append(f"{w} {path} missing")
                    elif local and path not in locked:
                        bad.append(f"{w} {path} is not lock-listed")
                if len(bad) == n0:
                    checks.append((cid, root / os.path.dirname(m.group(1)) / "plants.py"))
            if any(c == cid for _, c in pairs):
                bad.append(f"{w} a launcher is not a gate check: no deploy profile may require it")
        elif kind == "claim-condition":  # Doug D2434: a scope condition of the claim; no host check, no gate
            if inst != "-":
                bad.append(f"{w} a claim-condition has no host check (instances must be '-')")
            if not (status == "library" or status.startswith("cited:")):
                bad.append(f"{w} a claim-condition's status is library or cited:<row> (got {status!r})")
            if any(c == cid for _, c in pairs):
                bad.append(f"{w} a claim-condition is not a gate check: no deploy profile may require it")
        if row != "-" and row not in prem:
            bad.append(f"{w} row {row!r} is not a premises.tsv id or a program-set id")
        if status == "library":
            pass
        elif status.startswith("required:"):
            if (status[9:], cid) not in pairs:
                bad.append(f"{w} status {status} but deploy-profiles.tsv has no ({status[9:]}, {cid}) row")
        elif status.startswith("cited:"):
            if status[6:] != row or row not in prem:
                bad.append(f"{w} status {status} must name its row column, a premises.tsv id or a program-set id")
        else:
            bad.append(f"{w} status {status!r} not library | required:<profile> | cited:<row>")
        for p, c in pairs:
            if c == cid and not (status == f"required:{p}" or status.startswith("cited:")):
                bad.append(f"{w} deploy-profiles.tsv profile {p} requires it, but its status is {status}")
    # Doug D2451 (R3 P1b): tools/deploy-params.tsv (profile, constraint, arg, value), lock-listed when present; each
    # row's (profile, constraint) is a profile requirement; arg is '@phases' (value a non-empty subset of
    # pre,seal,exit) or an option '--x'; a value's $-names are $IMAGE or $PID only, and $PID only for a check whose
    # @phases has seal.
    pp = os.path.join(t, "deploy-params.tsv")
    if os.path.exists(pp):
        if "tools/deploy-params.tsv" not in locked:
            bad.append("tools/deploy-params.tsv is not lock-listed")
        try:
            prm = tsv(pp, 4)
        except ValueError as e:
            prm = []; bad.append(f"deploy-params.tsv: {e}")
        ph = {}
        for p_, c_, arg, val in prm:
            if arg == "@phases":
                if (p_, c_) in ph:
                    bad.append(f"deploy-params.tsv ({p_}, {c_}): duplicate @phases")
                s = set(val.split(","))
                if not s or not s <= {"pre", "seal", "exit"}: bad.append(f"deploy-params.tsv ({p_}, {c_}): @phases {val!r} not a subset of pre,seal,exit")
                ph[(p_, c_)] = s
        for p_, c_, arg, val in prm:
            w_ = f"deploy-params.tsv ({p_}, {c_}, {arg})"
            if (p_, c_) not in pairs: bad.append(f"{w_}: ({p_}, {c_}) is not a deploy-profiles.tsv requirement")
            if arg != "@phases" and not re.fullmatch(r"--[a-z][a-z0-9-]*", arg): bad.append(f"{w_}: arg is not '@phases' or an option")
            names = set(re.findall(r"\$[A-Za-z_]+", val))
            if names - {"$IMAGE", "$PID"}: bad.append(f"{w_}: unknown {sorted(names - {'$IMAGE', '$PID'})}")
            if "$PID" in names and "seal" not in ph.get((p_, c_), {"pre", "exit"}): bad.append(f"{w_}: $PID needs @phases with seal")
    # reviewer-2 LOW-1 (33f6fcd4): a claim-condition is tied to the claims it scopes. Every CC-<...> id a
    # tools/claims.tsv note names must be a claim-condition row (BAD otherwise); a claim-condition no claims note
    # names is BAD: the CT0 claim row names CC-TR-IRQPUBLIC (sve-v CT0 stack), so the INFO stage is over.
    cp = os.path.join(t, "claims.tsv")
    notes = " ".join(l.split("\t")[4] for l in open(cp, encoding="utf-8").read().splitlines()[1:]
                     if l.count("\t") >= 4) if os.path.exists(cp) else ""
    kinds = {r[0]: r[1] for r in reg}
    for n in sorted(set(re.findall(r"\bCC-[A-Z][A-Z0-9-]*[A-Z0-9]\b", notes))):
        if kinds.get(n) != "claim-condition":
            bad.append(f"tools/claims.tsv names {n}, which is not a claim-condition row of constraints.tsv")
    for cid, kind, *_ in reg:
        if program and kind == "claim-condition" and not re.search(r"\b%s\b" % re.escape(cid), notes):
            bad.append(f"{cid}: claim-condition named by no tools/claims.tsv note (an orphan scopes no claim)")
    if plants and not bad:
        for cid, pl in checks:
            t0 = time.time()
            try:
                r = subprocess.run([sys.executable, "-I", str(pl)], capture_output=True, text=True,
                                   timeout=120, cwd=root)
            except subprocess.TimeoutExpired:
                bad.append(f"{cid}: {pl} timed out (120 s)")
                continue
            got = [l.split() for l in r.stdout.splitlines() if l.startswith("PLANT ")]
            if r.returncode != 0 or not got:
                bad.append(f"{cid}: {pl} rc {r.returncode}, {len(got)} plants: {(r.stdout + r.stderr)[-300:]}")
            for g in got:
                # PLANT <name> <expected> <rc> VERDICT <v>
                if len(g) < 6 or g[2] != g[5] or (g[3] == "0") != (g[5] == "PASS"):
                    bad.append(f"{cid}: plant {' '.join(g[1:])} does not meet its expectation")
            print(f"INFO {cid}: {len(got)} plants, {time.time() - t0:.2f} s")
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=Path(__file__).resolve().parents[1])
    ap.add_argument("--program-root")
    ap.add_argument("--no-plants", action="store_true")
    a = ap.parse_args()
    t0 = time.time()
    bad = check(a.root, not a.no_plants, a.program_root)
    for b in bad:
        print("BAD " + b)
    print(f"C-constraint: {'BAD' if bad else 'OK'} {time.time() - t0:.4f} s")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
