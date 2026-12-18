#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D-IDVIEW numeric projection on GB10. Sample every CPU at launch and exit.
Read the three values from the generated view bound to D-IDVIEW.
No inference about F0 or intervening states. Trust the host compiler, kernel,
mounts, supervisor and stable CPU configuration between readings.
"""
import argparse
import json
import runpy
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROFILE = runpy.run_path(str(HERE.parents[1] / "tools/host_view.py"))["read"]()
COUNT = len(PROFILE["midrs"])


def expected():
    rows = (HERE.parents[1] / "hosts/gb10/premises.tsv").read_text().splitlines()
    row, = [s.split("\t") for s in rows if s.startswith("D-IDVIEW\t")]
    if len(row) != 8 or row[2] != "OSWitness.Standard.V1Cfg.gb10IdView":
        raise ValueError("D-IDVIEW row changed")
    return PROFILE["view"]


def measure():
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "read"
        env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C"}
        subprocess.run(["/usr/bin/cc", "-Wall", "-Werror", "-o", exe, HERE / "read.c"],
                       env=env, check=True, timeout=15)
        return subprocess.run([exe, str(COUNT)], env=env, check=True, timeout=10,
                              stdout=subprocess.PIPE, text=True).stdout


def sample(root):
    cpu = "sys/devices/system/cpu"

    def census():
        for name in ("possible", "present", "online"):
            path = f"{cpu}/{name}"
            print(f"NODE /{path}")
            if (root / path).read_text().strip() != f"0-{COUNT - 1}":
                raise ValueError(f"incomplete CPU view at {path}")

    want = expected()
    census()
    lines = measure().splitlines()
    census()
    if len(lines) != COUNT:
        raise ValueError(f"expected {COUNT} CPU readings, got {len(lines)}")
    for cpu_id, line in enumerate(lines):
        if line != " ".join(map(str, [cpu_id, *want])):
            raise ValueError(f"CPU {cpu_id} expected {want}, got {line!r}")
        print(f"PASS CPU {cpu_id} CTR_EL0={want[0]:#x} DCZID_EL0={want[1]:#x} CNTFRQ_EL0={want[2]}")
    return lines


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path("/"))
    parser.add_argument("--phase", choices=("pre", "exit"), required=True)
    parser.add_argument("--state", type=Path, required=True)
    args = parser.parse_args()
    seen = sample(args.root)
    if args.phase == "pre":
        args.state.write_text(json.dumps(seen))
    elif json.loads(args.state.read_text()) != seen:
        raise ValueError("launch and exit samples differ")
    print("VERDICT PASS")


if __name__ == "__main__":
    try:
        main()
    except Exception as err:
        print(f"ERROR {err!r}")
        print("VERDICT FAIL")
        sys.exit(1)
