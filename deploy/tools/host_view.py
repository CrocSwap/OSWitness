# SPDX-License-Identifier: Apache-2.0
"""Load the same digest-pinned canonical view used by the generated Lean module."""
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[2]


def read():
    host = runpy.run_path(str(ROOT / "tools/host_profile.py"))
    data = (ROOT / ".lake/osw/profile.json").read_bytes()
    profile = host["checked"](json.loads(data))
    if data != host["canonical"](profile):
        raise ValueError("noncanonical host view")
    return profile
