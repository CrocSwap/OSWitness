#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate checked deployment ties. The registry supplies names, never Lean source."""
import argparse
import hashlib
import re
import runpy
from enum import Enum
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
catalog = runpy.run_path(str(ROOT / "tools/catalog.py"))
table = catalog["table"]
# Signatures live in this reviewed generator. A registry row selects a key,
# never a binder, an argument expression or a Lean type.
class Domain(Enum):
    STATE = "IsaWitness.Std.State"
    USER = "UserSide"
    PLACEMENT = "PlacementPolicy"
    CPU = "Nat"
    WORDS = "List (BitVec 32)"
    STARTS = "IsaWitness.Std.State → Prop"


class Signature(NamedTuple):
    entry: str
    groups: tuple[tuple[Domain, tuple[str, ...]], ...]
    sat: str
    fal: str


SCOPES = {
    "def:OSWitness.Deploy.ExtDebugQuiet": Signature(
        "EXTDEBUG", ((Domain.STATE, ("s",)),), "debugSat", "debugFal"),
    "env:OSWitness.Deploy.HwFlagUpdate": Signature(
        "HWAFDBM", ((Domain.USER, ("u", "v")),), "flagSat", "flagFal"),
    "def:OSWitness.Deploy.SimdEnabled.Holds": Signature(
        "SIMD-ENABLED", ((Domain.STATE, ("s",)),), "simdSat", "simdFal"),
    "def:OSWitness.Deploy.LinuxMapAll.WalkAllRam": Signature(
        "LINUXMAP-WALK-ALL", ((Domain.STATE, ("s",)),), "walkAllSat", "walkAllFal"),
    "def:OSWitness.Deploy.LinuxMapAll.PagesAllRam": Signature(
        "LINUXMAP-PAGES-ALL", ((Domain.STATE, ("s",)),), "pagesAllSat", "pagesAllFal"),
    "def:OSWitness.Deploy.LimitedOrder.Holds": Signature(
        "NO-LOREGION", ((Domain.WORDS, ("ws",)), (Domain.STARTS, ("starts",))),
        "limitedSat", "limitedFal"),
}
NAME = r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*"


def binders(groups):
    """Render the quantifiers and application from the same ordered groups."""
    if not groups:
        raise ValueError("empty deployment scope")
    variables, quantifiers = [], []
    for domain, names in groups:
        if not isinstance(domain, Domain) or not isinstance(names, tuple) or not names:
            raise ValueError("invalid deployment binder group")
        for name in names:
            if not re.fullmatch(r"[a-z][A-Za-z0-9_]*", name) or name in variables:
                raise ValueError("invalid or repeated deployment argument")
            variables.append(name)
        quantifiers.append(f"∃ {' '.join(names)} : {domain.value}, ")
    return "".join(quantifiers), " ".join(variables)


def obligation(tie, sat, fal):
    sig = SCOPES.get(tie)
    if not sig or (sat, fal) != (sig.sat, sig.fal) or sat == fal:
        raise ValueError(f"{tie}: require known signature and matching witness pair")
    scope, args = binders(sig.groups)
    term = tie.split(":")[1] + " " + args
    return [f"example : {scope}{neg}{term} := {proof}"
            for neg, proof in [("", sat), ("¬ ", fal)]]


MODULES = {"LibraryStates": "import", "Attribute": "meta import", "LibraryWitness": "import"}

def check_modules(repo):
    directory = repo / "OSWitness/DeployTies"
    actual = {p.relative_to(directory).as_posix() for p in directory.rglob("*.lean")}
    want = {m + ".lean" for m in MODULES} | {"Ties.lean"}
    if actual != want:
        raise ValueError(f"DeployTies module inventory mismatch: {sorted(actual ^ want)}")

# D3338 supersedes D2522 for sixteen rows only. The remaining exceptions
# retain D2522. Historical ruling SHA256 at 02e55a5f:
# 3a11cff76f8d67c31d2f16adcf1a75cbd5fa4b99e6ae393004c76634d91c410d
RULING_SHA = "96f4317dac12d9bd19d2b29664cc28e84bc1194d250ab056ad6dfd89dcbed728"
UNTIED_SHA = "acf3022e24877e49cf70bf55a160f4822d62245faa36b2827bb25ee27320e58e"
LIBRARY_SHA = "e6f0129ee304c521fc3bf9f9da741c1bace23953e4cc21fb140f24d43329640f"
bindings = runpy.run_path(str(ROOT / "tools/bindings.py"))
TARGETS = bindings["TARGETS"]

def generate(root=ROOT):
    signed = root / "ruling.tsv"
    if hashlib.sha256(signed.read_bytes()).hexdigest() != RULING_SHA:
        raise ValueError("D3338: ruling digest mismatch")
    approved = table(signed, "entry disposition meaning_or_reason risk")
    typed = {key: meaning.split(" — ", 1)[0]
             for key, status, meaning, _ in approved if status == "typed"}
    if typed != TARGETS or len(approved) != len({r[0] for r in approved}):
        raise ValueError("D3338: typed selection mismatch")
    rows = table(root / "library.tsv", catalog["ENTRY"] + " lean sat fal")
    untied = table(root / "untied.tsv", "name ruling")
    exceptions = dict(untied)
    if len(exceptions) != len(untied):
        raise ValueError("duplicate exception")
    if untied != [[r[0],"D2522"] for r in approved if r[1] == "untied"]:
        raise ValueError("D2522: exception inventory differs from ruling")
    if hashlib.sha256((root / "untied.tsv").read_bytes()).hexdigest() != UNTIED_SHA:
        raise ValueError("D3338: exception inventory digest mismatch")
    out = ["""/- SPDX-License-Identifier: Apache-2.0 -/
module
""" + bindings["IMPORTS"] + """import OSWitness.Deploy.Interface
import IsaWitness.Chip.Export.DeploymentFacts
""" + "".join(f"{op} OSWitness.DeployTies.{mod}\n" for mod, op in MODULES.items()) + """meta import Lean
/- Generated by deploy/tools/tieslean.py. Do not edit. -/
open Lean OSWitness.Contract OSWitness.Deploy OSWitness.DeployTies
set_option autoImplicit false"""]
    fields, defs, used, ids = set(), set(), set(), set()
    fields.update(k[6:] for k in typed if k.startswith("field:"))
    entries = {k[6:]: target for k, target in typed.items() if k.startswith("entry:")}
    pending = set(SCOPES)
    expected = {"NORME": ["FEAT_RME"], "HWAFDBM": ["FEAT_HAFDBS", "FEAT_HAFT"]}
    for row in rows:
        cid, spec, sat, fal = row[0], *row[9:]
        if not re.fullmatch(r"[A-Z][A-Z0-9-]*", cid):
            raise ValueError("bad id")
        if cid in ids:
            raise ValueError(f"{cid}: duplicate entry")
        ids.add(cid)
        out.append(f"\n-- {cid}")
        ties = spec.split(";")
        if [t[5:] for t in ties if t.startswith("chip:")] != expected.pop(cid, []):
            raise ValueError(f"{cid}: chip feature inventory mismatch")
        preds = [x for x in ties if x.startswith(("def:", "env:"))]
        if len(preds) > 1 or (not preds and (sat, fal) != ("-", "-")):
            raise ValueError(f"{cid}: inconsistent proofs")
        for tie in ties:
            field = re.fullmatch(r"field:("+NAME+r")=(true|false)", tie)
            chip = re.fullmatch(r"chip:(FEAT_[A-Z0-9_]+)", tie)
            if field:
                path, value = field.groups()
                fields.add(path.split(".")[0])
                out.append(f"example {{O : OSContract}} (d : DeploymentConstraints O) : Prop := d.{path} = {value}")
            elif chip:
                feature, = chip.groups()
                for core in ("X925","A725"):
                    out.append(f"example := (show IsaWitness.Chip.GB10.implemented{core} .{feature} = some _ from "
                               f"IsaWitness.Chip.GB10.{core}_{feature[5:]})")
            elif tie in preds:
                if tie not in pending or SCOPES[tie].entry != cid:
                    raise ValueError(f"{cid}: unexpected deployment predicate {tie}")
                pending.remove(tie)
                defs.add(tie.split(":")[1])
                out.extend(obligation(tie,sat,fal))
            elif tie.startswith("binding:") and len(ties) == 1:
                if entries.pop(cid, None) != tie[8:]:
                    raise ValueError(f"{cid}: typed binding mismatch")
                out.append("-- Typed below")
            elif tie.startswith("untied:") and len(ties) == 1:
                key = "entry:" + cid
                if exceptions.get(key) != tie[7:]:
                    raise ValueError(f"{cid}: missing ruling")
                used.add(key)
                out.append("-- Untied under " + tie[7:])
            else:
                raise ValueError(f"{cid}: invalid tie {tie}")
    if entries:
        raise ValueError(f"missing typed entries {sorted(entries)}")
    if pending:
        raise ValueError(f"missing deployment predicates {sorted(pending)}")
    if expected:
        raise ValueError("missing chip feature rows")
    if used != {k for k in exceptions if k.startswith("entry:")}:
        raise ValueError("unused entry ruling")
    for kind, covered in (("field", fields), ("def", defs)):
        for key in exceptions:
            if key.startswith(kind + ":"):
                n = key.split(":")[1]
                if n in covered:
                    raise ValueError(f"redundant exception {key}")
                covered.add(n)
    def names(ns):
        return "[" + ", ".join("`" + x for x in sorted(ns)) + "]"
    out.extend(["", "run_meta do",
        f"  let expected : List Name := {names(fields)}",
        "  let actual := getStructureFields (← getEnv) ``DeploymentConstraints",
        "  unless actual.all expected.contains && expected.all actual.contains do",
        '    throwError "deployment field coverage mismatch {actual} vs {expected}"',
        f"  let covered : List Name := {names(defs)}",
        "  let existing := #[``ExtDebugQuiet, ``HwFlagUpdate]",
        "  for n in existing ++ deploymentTags.getState (← getEnv) do",
        '    unless covered.contains n do throwError "unbound deployment predicate {n}"'])
    # Preserve the specific diagnostics for malformed predicates above.
    if hashlib.sha256((root / "library.tsv").read_bytes()).hexdigest() != LIBRARY_SHA:
        raise ValueError("D3338: library digest mismatch")
    return "\n".join(out) + "\n" + bindings["obligations"]()

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    dest = ROOT.parent / "OSWitness/DeployTies/Ties.lean"
    content = generate()
    if args.check:
        if dest.read_bytes() != content.encode():
            raise SystemExit("Ties.lean drift")
    else:
        dest.write_text(content)
