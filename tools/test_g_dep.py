# SPDX-License-Identifier: Apache-2.0
"""Inherited package names must be unique even when the last entry is correct."""
import json
from pathlib import Path
import runpy
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]


class InheritedPackages(unittest.TestCase):
    def test_duplicate_name(self):
        check = runpy.run_path(str(ROOT / "tools/gates.py"))["g_dep"]
        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        packages = manifest["packages"]
        runtime = next(p for p in packages if p["name"] == "IsaWitnessRuntime")
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lakefile.toml").write_bytes((ROOT / "lakefile.toml").read_bytes())
            for first in (dict(runtime, dir="wrong"), runtime):
                with self.subTest(first=first):
                    data = dict(manifest, packages=[first, *packages])
                    (root / "lake-manifest.json").write_text(json.dumps(data))
                    self.assertIn("duplicate inherited package name in lake-manifest.json", check(tmp, []))


if __name__ == "__main__":
    unittest.main()
