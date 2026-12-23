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
    if error and body == src:
        raise SystemExit(f"{name}: probe fixture drift")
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
probe("wrong chip value", src.replace("X925_RME", "X925_HAFDBS"), "Type mismatch")
probe("uncovered field", src.replace("`observers, ", ""), "deployment field coverage mismatch")
probe("removed flag predicate", src.replace("`OSWitness.Deploy.HwFlagUpdate, ", "`Unrelated, "),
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

# Inject one signature only into this process. The active inventory and
# DeploymentConstraints remain unchanged.
domain = ties["Domain"]
signature = ties["Signature"]
key = "def:permitsCpu"
ties["SCOPES"][key] = signature("PROBE",
    ((domain.PLACEMENT, ("policy",)), (domain.CPU, ("cpu",))), "cpuSat", "cpuFal")
body = """module
import OSWitness.Deploy.Interface
open OSWitness.Deploy
set_option autoImplicit false
def permitsCpu (policy : PlacementPolicy) (cpu : Nat) : Prop :=
  cpu ∈ policy.cpus
theorem cpuSat : ∃ p : PlacementPolicy, ∃ n : Nat, permitsCpu p n :=
  ⟨⟨[0], false⟩, 0, by simp [permitsCpu]⟩
theorem cpuFal : ∃ p : PlacementPolicy, ∃ n : Nat, ¬ permitsCpu p n :=
  ⟨⟨[0], false⟩, 1, by simp [permitsCpu]⟩
"""
body += "\n".join(ties["obligation"](key, "cpuSat", "cpuFal")) + "\n"
probe("heterogeneous witness pair", body)


def mutate(label, fragment, replacement, error):
    if body.count(fragment) != 1:
        raise SystemExit(f"{label}: probe fixture drift")
    probe(label, body.replace(fragment, replacement), error)


mutate("positive proof in negative slot", " := cpuFal", " := cpuSat", "Type mismatch")
mutate("negative proof in positive slot", " := cpuSat", " := cpuFal", "Type mismatch")
mutate("missing CPU binder", "∃ cpu : Nat, permitsCpu", "permitsCpu", "Unknown identifier")
mutate("swapped domains", "permitsCpu policy cpu := cpuSat",
       "permitsCpu cpu policy := cpuSat", "Application type mismatch")
mutate("positive example off placement", "[0], false⟩, 0", "[1], false⟩, 0", "unsolved goals")
mutate("negative example on placement", "[0], false⟩, 1", "[1], false⟩, 1", "unsolved goals")
for value in ("True", "False"):
    mutate("membership constant " + value, "cpu ∈ policy.cpus", value, "unsolved goals")
