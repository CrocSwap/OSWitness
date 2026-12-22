#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run lake env python3 -I deploy/tools/test-bindings.py after the build."""
import runpy
import subprocess
import tempfile
import time
from pathlib import Path

api = runpy.run_path(str(Path(__file__).with_name("tieslean.py")))
candidate = api["ROOT"]
generate = api["generate"]
keys = api["TARGETS"]
if len(keys) != 16 or sum(k.startswith("entry:") for k in keys) != 8:
    raise SystemExit("expected eight entries and eight fields")
src = generate(candidate)
if (candidate.parent / "OSWitness/DeployTies/Ties.lean").read_bytes() != src.encode():
    raise SystemExit("typed source drift")


def reject(name, why, operation):
    try:
        operation()
    except ValueError as exc:
        if why not in str(exc):
            raise
        print("PASS", name, str(exc))
        return
    raise SystemExit(f"accepted {name}")


def read(name):
    return [line.split("\t") for line in (candidate / name).read_text().splitlines()]


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    for file in ("ruling.tsv", "library.tsv", "untied.tsv"):
        (root / file).write_bytes((candidate / file).read_bytes())

    def plant(name, why, rows, file="ruling.tsv"):
        path = root / file
        path.write_text("".join("\t".join(r) + "\n" for r in rows))
        try:
            reject(name, why, lambda: generate(root))
        finally:
            path.write_bytes((candidate / file).read_bytes())

    for key in keys:
        rows = read("ruling.tsv")
        row = next(r for r in rows if r[0] == key)
        row[2] = "OSWitness.Deploy.Unrelated — wrong declaration"
        plant(key, "ruling digest mismatch", rows)
        if key.startswith("entry:"):
            lib = read("library.tsv")
            next(r for r in lib if r[0] == key[6:])[9] = "untied:D2522"
            plant(key, "missing ruling", lib, "library.tsv")

    rows = read("ruling.tsv")
    typed = [i for i, r in enumerate(rows) if r[1] == "typed"]
    first, second = typed[:2]
    plant("missing", "ruling digest mismatch", rows[:first] + rows[first + 1:])
    plant("duplicate", "ruling digest mismatch", rows + [rows[first]])
    rows[first][2], rows[second][2] = rows[second][2], rows[first][2]
    plant("swapped", "ruling digest mismatch", rows)
    rows = read("ruling.tsv")
    rows[first][1] = "untied"
    plant("downgrade", "ruling digest mismatch", rows)
    rows = read("ruling.tsv")
    next(r for r in rows if r[0] == "field:Executes")[1] = "typed"
    plant("Executes", "ruling digest mismatch", rows)
    plant("stale exception", "exception inventory",
          read("untied.tsv") + [["field:chip", "D2522"]], "untied.tsv")
    lib = read("library.tsv")
    a, b = [r for r in lib if r[9].startswith("binding:")][:2]
    a[9], b[9] = b[9], a[9]
    plant("library swap", "typed binding mismatch", lib, "library.tsv")
    rows = read("ruling.tsv")
    a, b = [next(r for r in rows if r[0] == key) for key in ("field:placement", "field:chip")]
    a[2], b[2] = b[2], a[2]
    plant("shared-target prose swap", "ruling digest mismatch", rows)
    rows = read("ruling.tsv")
    rows[first][3] += "."
    plant("risk drift", "ruling digest mismatch", rows)
    lib = read("library.tsv")
    lib[1][2] += "."
    plant("library prose", "library digest mismatch", lib, "library.tsv")
    for name in ("ruling.tsv", "library.tsv", "untied.tsv"):
        path = root / name
        original = path.read_bytes()
        path.write_bytes(original.replace(b"\n", b"\r\n"))
        reject(name + " line endings", "digest mismatch", lambda: generate(root))
        path.write_bytes(original)

    def elaborate(text, failure=None):
        path = root / "Probe.lean"
        path.write_text(text)
        start = time.perf_counter()
        result = subprocess.run(["lean", "-EhasSorry", "-j2", str(path)],
                                capture_output=True, text=True, timeout=90)
        seconds = time.perf_counter() - start
        log = result.stdout + result.stderr
        if failure is None:
            if result.returncode:
                raise SystemExit(log[-1200:])
        elif not result.returncode or failure.lower() not in log.lower():
            raise SystemExit("unexpected Lean plant result " + log[-1200:])
        return seconds

    for label, old, new in [
        ("different deployment", "(launch : LaunchChecks d", "(other : DeploymentConstraints (linuxOS vvar vdso fa)) (launch : LaunchChecks other"),
        ("different platform", "(env : EffectSelection d p", "(other : PlatformSelection) (env : EffectSelection d other"),
        ("swapped proof", "os.compact, os.numa", "os.numa, os.compact"),
    ]:
        if src.count(old) != 1:
            raise SystemExit("plant marker mismatch")
        elapsed = elaborate(src.replace(old, new), "type mismatch")
        print("PASS", label, "Lean rejected", round(elapsed, 4))

    elaborate(src)
    print("PASS joint Lean obligation and 16 row pairs")
