# SPDX-License-Identifier: Apache-2.0
"""Resolve a GB10 library and optional program extension with disjoint namespaces."""
from hashlib import sha256
from pathlib import Path
import runpy

def table(path, columns):
    rows = [line.split("\t") for line in path.read_text().splitlines()]
    if not rows or rows[0] != columns.split():
        raise ValueError(f"{path}: expected {columns}")
    for n, row in enumerate(rows[1:], 2):
        if len(row) != len(rows[0]) or not all(x.strip() for x in row):
            raise ValueError(f"{path}:{n}: malformed row")
    return rows[1:]

HOST = "id kind constant statement owner evidence verdict level"
ENTRY = "id kind generic grades instances row status tier satisfier"
PROFILE = "profile constraint note"

def resolve(root, program=None):
    root = Path(root).resolve()
    lock = root / "lock.tsv"
    render = runpy.run_path(str(Path(__file__).with_name("relock.py")))["render"]
    if lock.read_bytes() != render(root).encode():
        raise ValueError("deploy/lock.tsv mismatch")
    lib = table(root / "library.tsv", ENTRY + " lean sat fal")
    profiles = table(root / "profiles.tsv", PROFILE)
    tiers = table(root / "tiers.tsv", "profile tier note")
    hosts = table(root / "hosts/gb10/premises.tsv", HOST)
    if any(r[7] not in ("chip", "os-deployment") for r in hosts):
        raise ValueError("invalid host level")
    if any(r[1] == "program-gate" for r in lib):
        raise ValueError("program-gate in library")
    ids = {r[0] for r in lib}
    if any(c not in ids for _, c, _ in profiles):
        raise ValueError("unknown library constraint")
    if len({r[0] for r in hosts}) != len(hosts):
        raise ValueError("duplicate host premise")
    if len(ids) != len(lib):
        raise ValueError("duplicate library id")
    by_host = {r[0] for r in hosts}
    if ids & by_host:
        raise ValueError(f"entry shadows host premise: {sorted(ids & by_host)}")
    for r in lib:
        if r[5] != "-" and r[5] not in by_host:
            raise ValueError(f"{r[0]}: missing host premise")
    missing = {r[0] for r in hosts if r[7] == "os-deployment"} - {r[5] for r in lib}
    if missing:
        raise ValueError(f"unreferenced host premises {sorted(missing)}")
    reg = [r[:9] for r in lib]
    if not program:
        return reg, profiles, tiers, hosts, {}, {}, set()
    t = Path(program).resolve() / "tools"
    files = [r for r in table(t / "lock.tsv", "kind path sha256") if r[0] == "file"]
    locked = {path: digest for _, path, digest in files}
    if len(files) != len(locked):
        raise ValueError("duplicate program lock path")
    inputs = [t / (name + ".tsv") for name in
              ("program-gates", "program-profiles", "deploy-programs", "premises")]
    inputs.extend(t.glob("programs/*/premises.tsv"))
    inputs.extend(t.glob("program-gates/*/*.py"))
    inputs.extend(t.glob("facts/*.tsv"))
    inputs.extend(t / f for f in ("claims.tsv", "deploy-params.tsv", "release.tsv") if (t / f).exists())
    # A disappeared locked file must not turn into an optional default.
    listed = {str(f.relative_to(t.parent)) for f in inputs}
    for key in locked:
        if key.startswith(("tools/program-gates/", "tools/facts/")) or (
            key.startswith("tools/programs/") and key.endswith("/premises.tsv")
        ) or key in {"tools/claims.tsv", "tools/deploy-params.tsv", "tools/release.tsv"}:
            if key not in listed:
                raise ValueError(f"{key}: locked input missing")
    for path in inputs:
        key = str(path.relative_to(t.parent))
        if key not in locked:
            raise ValueError(f"{key} is not lock-listed")
        if path.resolve() != path or not path.is_file() or sha256(path.read_bytes()).hexdigest() != locked[key]:
            raise ValueError(f"{key}: program lock mismatch")
    local = table(t / "program-gates.tsv", ENTRY)
    models = table(t / "premises.tsv", HOST)
    prog_of = {}
    seen = ids | by_host
    def reserve(key, kind):
        if key in seen:
            raise ValueError(f"duplicate {'CC' if key.startswith('CC-') else kind} id {key}")
        seen.add(key)
    for r in local:
        reserve(r[0], "entry")
        if r[1] != "program-gate":
            raise ValueError(f"{r[0]}: only program gates allowed")
    for r in models:
        reserve(r[0], "premise")
        if r[7] not in ("model", "retiring"):
            raise ValueError("non-model deployment premise outside library")
    for path in sorted((t / "programs").glob("*/premises.tsv")):
        for r in table(path, HOST + " tie relation"):
            reserve(r[0], "premise")
            if r[7] != "program":
                raise ValueError(f"{r[0]}: invalid program level")
            prog_of[r[0]] = path.parent.name
            models.append(r)
    own = table(t / "program-profiles.tsv", PROFILE)
    dprog, combined, grades = {}, [], []
    tier = {p: tr for p, tr, _ in tiers}
    for p, prog, base, release, digest in table(t / "deploy-programs.tsv", "profile program extends osw_release lock_sha"):
        if p in dprog or prog not in prog_of.values() or base not in tier:
            raise ValueError(f"{p}: duplicate profile, unknown program or unknown library profile {base}")
        if digest != sha256(lock.read_bytes()).hexdigest():
            raise ValueError(f"{p}: stale deploy lock")
        dprog[p] = prog
        combined.extend([p, c, note] for b, c, note in profiles if b == base)
        grades.append([p, tier[base], base])
    if any(p not in dprog or c not in {r[0] for r in local} for p, c, _ in own):
        raise ValueError("invalid program profile extension")
    return reg + local, combined + own, grades, hosts + models, prog_of, dprog, locked
