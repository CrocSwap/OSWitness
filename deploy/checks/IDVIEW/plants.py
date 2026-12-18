#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run the real CLI with synthetic CPU files and a simulated MRS subprocess.
The production reader has no switch to substitute a register transcript.
"""
import functools
import runpy
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CPU = "sys/devices/system/cpu"
PROFILE = runpy.run_path(str(HERE.parents[1] / "tools/host_view.py"))["read"]()
VIEW = PROFILE["view"]
COUNT = len(PROFILE["midrs"])
BASE = {f"{CPU}/{k}": f"0-{COUNT-1}\n" for k in ("possible", "present", "online")}
LINES = [" ".join(map(str, [cpu, *VIEW])) + "\n" for cpu in range(COUNT)]
# Run under -I as a separate process, replacing only the reader's subprocess boundary.
STUB = """
import runpy, sys
from pathlib import Path
from unittest.mock import patch
root = Path(sys.argv[sys.argv.index("--root") + 1])
def read():
    return (root / "mrs").read_text()
with patch("subprocess.run") as run:
    run.return_value.stdout = read()
    runpy.run_path(CHECK, run_name="__main__")
"""


def tests(check):
    runner = runpy.run_path(str(HERE.parents[1] / "tools" / "host_plants.py"))["plant"]
    plant = functools.partial(runner, check, dict(BASE, mrs="".join(LINES)))
    plant("all-cpus", "PASS")
    plant("offline", pre={f"{CPU}/online": f"0-{COUNT-2}"})
    plant("extra", pre={f"{CPU}/possible": f"0-{COUNT}"})
    plant("missing-census", during={f"{CPU}/present": None})
    plant("short", pre={"mrs": "".join(LINES[:-1])})
    plant("duplicate", pre={"mrs": "".join(LINES[:-1] + [LINES[0]])})
    plant("bad-output", pre={"mrs": "".join(LINES[:-1] + ["bad\n"])})
    plant("no-output", pre={"mrs": ""})
    for col, name in enumerate(("ctr", "dczid", "cntfrq"), 1):
        lines = LINES.copy()
        fields = lines[-1].split()
        fields[col] = str(int(fields[col]) + 1)
        lines[-1] = " ".join(fields) + "\n"
        plant(name, pre={"mrs": "".join(lines)})
        plant(name + "-exit", during={"mrs": "".join(lines)})


def stub(wrapper, reader):
    wrapper.write_text("CHECK = " + repr(str(reader)) + "\n" + STUB)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        wrapper = Path(tmp) / "stub.py"
        stub(wrapper, HERE / "linux.py")
        tests(wrapper)
