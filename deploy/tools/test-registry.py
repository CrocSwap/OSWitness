#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Consumer dry run and fail-closed cases. No changes to the library under test."""
from hashlib import sha256
from pathlib import Path
import runpy
import tempfile
import shutil

root = Path(__file__).resolve().parents[1]
check = runpy.run_path(str(root / "tools/registry.py"))["check"]
catalog = runpy.run_path(str(root / "tools/catalog.py"))
digest = sha256((root / "lock.tsv").read_bytes()).hexdigest()

def plant(name, expected="", *, entry="TOY", row="D-TOY", base="linux-gb10-base",
          lock=digest, omit="", edit="", drop="", dup=False, cite="D-TOY", cc="CC-TR-IRQPUBLIC"):
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp) / "tools"
        def put(file, text):
            path = t / file
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        def emit(file, cols, *rows):
            put(file + ".tsv", "\t".join(cols.split()) + "\n" + "".join("\t".join(r) + "\n" for r in rows))
        emit("premises", catalog["HOST"])
        emit("programs/toy/premises", catalog["HOST"]+" tie relation",
             [row,"deployment-premise","-","toy","toy","-","pending","program","-","-"])
        emit("program-gates", catalog["ENTRY"], [entry,"program-gate","toy check","functional",
             "linux=tools/program-gates/TOY/linux.py",cite,"cited:"+cite,"base","program"])
        for file in ("linux.py", "plants.py"):
            put("program-gates/TOY/"+file, "# fixture\n")
        emit("program-profiles", catalog["PROFILE"], ["toy",entry,"toy fixture"])
        emit("deploy-programs","profile program extends osw_release lock_sha",
             ["toy","toy",base,"v0.1",lock])
        emit("claims","claim a b c note",["toy","-","-","-",cc])
        phases = [["toy","TOY","@phases","pre,seal,exit"]]
        if dup:
            phases.append(["toy","TOY","@phases","pre,exit"])
        emit("deploy-params","profile constraint arg value",*phases)
        put("facts/toy.tsv", "key\tvalue\n")
        emit("lock","kind path sha256",*[
            ["file",str(f.relative_to(tmp)),sha256(f.read_bytes()).hexdigest()]
            for f in t.rglob("*") if f.is_file() and str(f.relative_to(t)) != omit])
        if drop:
            (t / drop).unlink()
        if edit:
            (t / edit).write_text("# edited after lock\n")
        bad = check(root, False, tmp)
        if (not expected and bad) or (expected and not any(expected in x for x in bad)):
            raise SystemExit(f"{name}: expected {expected or 'clean'}, got {bad}")
        print(f"PASS {name}: {expected or 'clean'}")

plant("second program")
plant("entry shadows policy","duplicate entry id NOPERF",entry="NOPERF")
plant("host premise shadow","duplicate premise id D-VHE",row="D-VHE")
plant("CC shadow","duplicate CC id CC-TR-IRQPUBLIC",entry="CC-TR-IRQPUBLIC")
plant("foreign row","must cite a program-set row",cite="D-LAUNCHSTATE")
plant("unknown base","unknown library profile",base="absent")
plant("obsolete lock","stale deploy lock",lock="0"*64)
plant("orphan","an orphan",cc="-")
plant("unknown CC","not a claim-condition",cc="CC-BOGUS")

plant("unlocked premise", "premises.tsv is not lock-listed", omit="programs/toy/premises.tsv")
plant("tampered program check", "linux.py: program lock mismatch", edit="program-gates/TOY/linux.py")
with tempfile.TemporaryDirectory() as tmp:
    copy = Path(tmp) / "deploy"
    shutil.copytree(root, copy)
    library = copy / "library.tsv"
    library.write_text(library.read_text().replace("\nEXTDEBUG\t", "\nD-VHE\t"))
    (copy / "lock.tsv").write_text(runpy.run_path(str(root / "tools/relock.py"))["render"](copy))
    if not any("entry shadows host premise" in e for e in check(copy, False)):
        raise SystemExit("relocked host collision escaped")
    print("PASS entry shadows host premise")

for path in ("deploy-params.tsv", "facts/toy.tsv", "programs/toy/premises.tsv"):
    plant("deleted " + path, path + ": locked input missing", drop=path)
plant("duplicate phases", "duplicate @phases", dup=True)

with tempfile.TemporaryDirectory() as tmp:
    repo = Path(tmp)
    inventory = runpy.run_path(str(root / "tools/tieslean.py"))
    target = repo / "OSWitness/DeployTies"
    target.mkdir(parents=True)
    for mod in [*inventory["MODULES"], "Ties"]:
        (target / (mod + ".lean")).touch()
    inventory["check_modules"](repo)
    (target / "Unimported.lean").touch()
    for decoy in ("", 'def decoy := "text\nimport OSWitness.DeployTies.Unimported\n"'):
        (target / "LibraryWitness.lean").write_text(decoy)
        try:
            inventory["check_modules"](repo)
        except ValueError as e:
            if "Unimported.lean" not in str(e):
                raise
        else:
            raise SystemExit("unimported module escaped coverage")
        print("PASS unimported module", "with decoy" if decoy else "alone")

with tempfile.TemporaryDirectory() as tmp:
    copy = Path(tmp) / "deploy"
    shutil.copytree(root, copy)
    generate = runpy.run_path(str(root / "tools/tieslean.py"))["generate"]
    for name, error in (("ruling.tsv", "digest mismatch"), ("untied.tsv", "exception inventory")):
        path = copy / name
        original = path.read_bytes()
        path.write_bytes(original.replace(b"D2522", b"D9999") if name == "untied.tsv" else original+b" ")
        try:
            generate(copy)
        except ValueError as e:
            if error not in str(e):
                raise
        else:
            raise SystemExit(f"altered {name} accepted")
        path.write_bytes(original)
        print("PASS D2522", name)

# Use two domains to catch misplaced quantifiers and lost argument groups.
domain = inventory["Domain"]
binders = inventory["binders"]
placement = (domain.PLACEMENT, ("policy",))
cpu = (domain.CPU, ("cpu",))
if binders((placement, cpu)) != ("∃ policy : PlacementPolicy, ∃ cpu : Nat, ", "policy cpu"):
    raise SystemExit("heterogeneous signature lost a binder or changed argument order")
print("PASS heterogeneous deployment signature")


def rejects(label, fn, *args):
    try:
        fn(*args)
    except ValueError:
        print("PASS", label)
        return
    raise SystemExit(f"accepted {label}")


rejects("empty signature", binders, ())
rejects("empty argument group", binders, ((domain.USER, ()),))
rejects("raw type", binders, (("Nat", ("n",)),))
rejects("duplicate argument", binders, (cpu, cpu))
rejects("argument syntax", binders, ((domain.CPU, ("n : Nat",)),))
rejects("unknown predicate", inventory["obligation"], "def:Unknown", "pos", "neg")
rejects("witness syntax", inventory["obligation"], "def:OSWitness.Deploy.ExtDebugQuiet",
        "by trivial", "debugFal")

with tempfile.TemporaryDirectory() as tmp:
    copy = Path(tmp) / "deploy"
    shutil.copytree(root, copy)
    library = copy / "library.tsv"
    original = library.read_text()
    ext = next(row for row in original.splitlines() if row.startswith("EXTDEBUG\t"))
    for label, old, new, reason in (
        ("wrong entry", ext, ext.replace("EXTDEBUG\t", "WRONGID\t", 1), "unexpected deployment predicate"),
        ("duplicate entry", ext, ext+"\n"+ext, "duplicate entry"),
        ("lost predicate", ext, ext.rsplit(";def:", 1)[0]+"\t-\t-", "missing deployment predicates"),
        ("reversed proofs", "debugSat\tdebugFal", "debugFal\tdebugSat", "matching witness pair"),
        ("missing negative", "flagSat\tflagFal", "flagSat\t-", "matching witness pair"),
    ):
        if original.count(old) != 1:
            raise SystemExit(f"{label}: fixture drift")
        library.write_text(original.replace(old, new))
        try:
            generate(copy)
        except ValueError as error:
            if reason not in str(error):
                raise
            print("PASS", label)
        else:
            raise SystemExit(f"accepted {label}")
