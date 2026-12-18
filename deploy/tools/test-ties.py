#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run against built imports with lake env python3 -I deploy/tools/test-ties.py."""
from pathlib import Path
import runpy
import subprocess
import tempfile

root = Path(__file__).resolve().parents[2]
ties = runpy.run_path(str(root / "deploy/tools/tieslean.py"))
src = (root / "OSWitness/DeployTies/Ties.lean").read_text()

def probe(name, body, error=None):
    with tempfile.TemporaryDirectory(dir=root) as d:
        f = Path(d) / "Probe.lean"
        f.write_text(body)
        r = subprocess.run(["lean", "-EhasSorry", "-j2", str(f)], cwd=root, timeout=45,
                           capture_output=True, text=True)
        log = r.stdout + r.stderr
        if (error is None and r.returncode) or (error and (r.returncode == 0 or error not in log)):
            raise SystemExit(f"{name}: unexpected result\n{log[-800:]}")
        print("PASS", name)

probe("clean", src)
probe("missing field", src.replace("d.observers.tracer", "d.observers.absent"), "absent")
probe("wrong chip value", src.replace(".FEAT_RME = some false", ".FEAT_RME = some true"), "rfl")
probe("uncovered field", src.replace("`observers, ", ""), "deployment field coverage mismatch")
probe("removed flag predicate", src.replace("`OSWitness.Deploy.HwFlagUpdate]", "`Unrelated]"),
      "unbound deployment predicate")
probe("uncovered predicate", src.replace("run_meta do",
      "@[deploy_constraint] def planted (b : Bool) : Prop := b = true\nrun_meta do"),
      "unbound deployment predicate")
for p in ("ExtDebugQuiet","HwFlagUpdate"):
    for val in ("True","False"):
        vars = "(_ : IsaWitness.Std.State)" if p == "ExtDebugQuiet" else "(_ _ : UserSide)"
        bad = src.replace("OSWitness.Deploy."+p+" ", "badPredicate ")
        bad = bad.replace("set_option autoImplicit false",
                          f"set_option autoImplicit false\ndef badPredicate {vars} : Prop := {val}")
        probe(p+" constant "+val, bad, "Type mismatch")
