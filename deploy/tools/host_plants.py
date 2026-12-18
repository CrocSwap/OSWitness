# SPDX-License-Identifier: Apache-2.0
"""Exercise an isolated host check against a temporary proc/sys/boot tree."""
import subprocess
import sys
import tempfile
from pathlib import Path


def plant(check, files, name, expect="FAIL", *, pre=None, during=None):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)

        def apply(changes):
            for rel, value in changes.items():
                path = root / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                if value is None:
                    path.unlink()
                elif isinstance(value, bytes):
                    path.write_bytes(value)
                else:
                    path.write_text(value)

        def run(phase):
            return subprocess.run([sys.executable, "-I", check, "--root", root, "--phase", phase,
                                   "--state", root / "state"], capture_output=True, text=True, timeout=10)

        apply(files)
        apply(pre or {})
        result = run("pre")
        if during is not None or expect == "PASS":
            if result.returncode or result.stdout.splitlines()[-1:] != ["VERDICT PASS"]:
                raise RuntimeError(f"{name}: unexpected pre failure {result}")
            apply(during or {})
            result = run("exit")
        verdict = [s for s in result.stdout.splitlines() if s.startswith("VERDICT ")]
        print(f"PLANT {name} {expect} {result.returncode} {verdict[0] if len(verdict) == 1 else 'VERDICT NONE'}")
