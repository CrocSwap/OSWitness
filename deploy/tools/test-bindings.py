#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Offline only. Run lake env python3 -I deploy/tools/test-bindings.py CANDIDATE."""
import runpy
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

api = runpy.run_path(str(Path(__file__).with_name("bindings.py")))
candidate = Path(sys.argv[1])
generate = api["generate"]
baseline = api["legacy"]["generate"]
keys = api["TARGETS"]
if len(keys) != 16 or sum(k.startswith("entry:") for k in keys) != 8:
    raise SystemExit("expected eight entries and eight fields")
src = generate(candidate)
api["check"](candidate, src.encode())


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
        plant(key, "binding target", rows)
        if key.startswith("entry:"):
            lib = read("library.tsv")
            next(r for r in lib if r[0] == key[6:])[9] = "untied:D2522"
            plant(key, "library binding", lib, "library.tsv")

    rows = read("ruling.tsv")
    typed = [i for i, r in enumerate(rows) if r[1] == "typed"]
    first, second = typed[:2]
    plant("missing", "ruling inventory", rows[:first] + rows[first + 1:])
    plant("duplicate", "duplicate ruling", rows + [rows[first]])
    rows[first][2], rows[second][2] = rows[second][2], rows[first][2]
    plant("swapped", "binding target", rows)
    rows = read("ruling.tsv")
    rows[first][1] = "untied"
    plant("downgrade", "disposition", rows)
    rows = read("ruling.tsv")
    next(r for r in rows if r[0] == "field:Executes")[1] = "typed"
    plant("Executes", "unrelated ruling", rows)
    plant("stale exception", "exception inventory",
          read("untied.tsv") + [["field:chip", "D2522"]], "untied.tsv")
    lib = read("library.tsv")
    a, b = [r for r in lib if r[9].startswith("binding:")][:2]
    a[9], b[9] = b[9], a[9]
    plant("library swap", "library binding", lib, "library.tsv")
    reject("omitted proof", "typed source drift",
           lambda: api["check"](root, src.replace("example := firmware_sat", "").encode()))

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

    # Alternate order, using identical warm imports, flags and process lifetime.
    original = baseline()
    for label, left, right, count in [
        ("render", baseline, lambda: generate(candidate), 31),
        ("lean", lambda: elaborate(original), lambda: elaborate(src), 5),
    ]:
        results = [[], []]
        for i in range(count):
            for j in (i % 2, 1 - i % 2):
                start = time.perf_counter()
                (left, right)[j]()
                results[j].append(time.perf_counter() - start)
        a, b = map(statistics.median, results)
        print(label, "seconds", count, "medians", round(a, 6), round(b, 6),
              "delta", round(b-a, 6), "samples", [[round(t, 6) for t in ts] for ts in results])
    print("PASS joint Lean obligation and 16 row pairs")
