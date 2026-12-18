#!/usr/bin/env python3
"""Materialize or independently replay the host-dependent modules before Lake."""
import argparse
from hashlib import sha256
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import host_profile as host
import kernel_text

DEFAULT = host.ROOT / ".lake/osw"


def outputs():
    profile = host.checked(host.capture())
    files = {
        "OSWitness/Generated/Profile.lean": host.module(profile),
        "OSWitness/Generated/ProfileChecks.lean": host.checks(profile),
        "OSWitness/Generated/Vdso.lean": kernel_text.module(kernel_text.capture()),
        "profile.json": host.canonical(profile),
    }
    inputs = ["tools/kernel_text.py", "lean-toolchain", "tools/generate.py", "tools/host_profile.py",
              "deploy/checks/IDVIEW/read.c"]
    receipt = {
        "inputs": {p: sha256((host.ROOT / p).read_bytes()).hexdigest() for p in inputs},
        "outputs": {p: sha256(b).hexdigest() for p, b in files.items()},
        "mode": "100644",
    }
    files["receipt.json"] = host.canonical(receipt)
    return files


def verify(root, files):
    if root.is_symlink() or not root.is_dir():
        raise ValueError("expected a generated directory")
    expected = set(files) | {str(d) for p in files for d in Path(p).parents if str(d) != "."}
    if {str(f.relative_to(root)) for f in root.rglob("*")} != expected:
        raise ValueError("missing or extra generated paths")
    for rel in expected:
        f = root / rel
        if f.is_symlink():
            raise ValueError("linked output " + rel)
        if rel in files:
            if not f.is_file() or (f.stat().st_mode & 0o7777) not in (0o444, 0o644):
                raise ValueError("wrong mode " + rel)
            if f.read_bytes() != files[rel]:
                raise ValueError("stale output " + rel)


def generate(root, check):
    if root.absolute() != root.resolve():
        raise ValueError("output must not traverse links")
    files = outputs()
    if not check and not root.exists():
        root.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root.parent) as td:
            work = Path(td) / "stage"
            for rel, data in files.items():
                path = work / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(data)
                path.chmod(0o644)
            verify(work, files)
            work.rename(root)
    verify(root, files)
    print("Verified", len(files), "generated files")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DEFAULT)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    generate(args.out, args.check)
