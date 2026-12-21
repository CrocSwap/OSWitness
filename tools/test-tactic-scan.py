#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plant tests for OSWitness G-tactic (Doug D2957, D2958): bv_decide, native_decide, ofReduceBool."""
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
GATES = ROOT / "tools" / "gates.py"


def git(d, *args):
    r = subprocess.run(["git", "-C", str(d), *args], capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} failed: {r.stderr or r.stdout}")
    return r.stdout.strip()


def init_repo(td, base_files):
    git(td, "init", "-q", "-b", "main")
    git(td, "config", "user.name", "test")
    git(td, "config", "user.email", "test@local")
    for rel, content in base_files.items():
        p = Path(td) / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
    git(td, "add", "-A")
    git(td, "commit", "-q", "-m", "base")
    return git(td, "rev-parse", "HEAD")


def run_gate(td, base=None):
    cmd = [sys.executable, "-I", str(GATES), "--root", str(td), "--only", "G-tactic"]
    if base is not None:
        cmd += ["--base", base]
    r = subprocess.run(cmd, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def check_case(name, base_files, changes, expect_ok, expect_substrings=(), commit_changes=True,
               extra_base=None):
    with tempfile.TemporaryDirectory(prefix=f"g-tactic-{name}-") as td:
        base_sha = init_repo(td, base_files)
        for rel, content in changes.items():
            p = Path(td) / rel
            if content is None:
                p.unlink()
            else:
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(content, encoding="utf-8")
        if commit_changes and changes:
            git(td, "add", "-A")
            git(td, "commit", "-q", "-m", "cand")
        rc, out = run_gate(td, base=extra_base if extra_base is not None else base_sha)
        ok = (rc == 0)
        if ok != expect_ok:
            raise AssertionError(f"[{name}] expected ok={expect_ok}, got rc={rc}:\n{out}")
        for sub in expect_substrings:
            if sub not in out:
                raise AssertionError(f"[{name}] missing {sub!r} in output:\n{out}")


BASE_MIN = {"OSWitness/Machine/Ok.lean": "def ok : Nat := 1\n"}


def main():
    for tok, line in [
        ("bv_decide", "theorem bad : 1 = 1 := by bv_decide"),
        ("native_decide", "theorem bad : 2 + 2 = 4 := by native_decide"),
        ("ofReduceBool", "open Lean in theorem bad := ofReduceBool"),
        ("ofReduceBool", "theorem bad := Lean.ofReduceBool"),
        ("ofReduceBool", "theorem bad := _root_.Lean.ofReduceBool"),
        ("bv_decide", "theorem bad : True := by «bv_decide»"),
        ("native_decide", "theorem bad : True := by «native_decide»"),
        ("ofReduceBool", "theorem bad := Lean.«ofReduceBool»"),
    ]:
        check_case(
            f"added-{tok}",
            BASE_MIN,
            {"OSWitness/Deploy/Bad.lean": f"def x := 1\n{line}\n"},
            expect_ok=False,
            expect_substrings=(f"OSWitness/Deploy/Bad.lean:2: banned token {tok}",),
        )

    check_case(
        "modified-add-line",
        {"OSWitness/Machine/Ok.lean": "def a := 1\ndef b := 2\n"},
        {"OSWitness/Machine/Ok.lean": "def a := 1\ntheorem c : True := by bv_decide\ndef b := 2\n"},
        expect_ok=False,
        expect_substrings=("OSWitness/Machine/Ok.lean:2: banned token bv_decide",),
    )
    check_case(
        "modified-edit-preexisting",
        {"OSWitness/Deploy/Old.lean": "def a := 1\ntheorem old : True := by bv_decide\n"},
        {"OSWitness/Deploy/Old.lean": "def a := 1\ntheorem old : True := by bv_decide -- edited\n"},
        expect_ok=False,
        expect_substrings=("OSWitness/Deploy/Old.lean:2: banned token bv_decide",),
    )
    check_case(
        "unmask-block-comment",
        {"OSWitness/Deploy/Hidden.lean": "/-\ntheorem bad : True := by bv_decide\n-/\ndef ok := 1\n"},
        {"OSWitness/Deploy/Hidden.lean": "theorem bad : True := by bv_decide\ndef ok := 1\n"},
        expect_ok=False,
        expect_substrings=("OSWitness/Deploy/Hidden.lean:1: banned token bv_decide newly exposed",),
    )
    check_case(
        "char-literal-quote",
        BASE_MIN,
        {"OSWitness/Deploy/CharQ.lean": "def q := '\"'\ntheorem bad : True := by bv_decide\n"},
        expect_ok=False,
        expect_substrings=("OSWitness/Deploy/CharQ.lean:2: banned token bv_decide",),
    )
    check_case(
        "raw-string-quote",
        BASE_MIN,
        {"OSWitness/Deploy/RawQ.lean": 'def r := r#"a " b"#\ntheorem bad : True := by native_decide\n'},
        expect_ok=False,
        expect_substrings=("OSWitness/Deploy/RawQ.lean:2: banned token native_decide",),
    )
    check_case(
        "interp-string-code",
        BASE_MIN,
        {"OSWitness/Deploy/Interp.lean": 'def s := s!"val = {by bv_decide}"\n'},
        expect_ok=False,
        expect_substrings=("OSWitness/Deploy/Interp.lean:1: banned token bv_decide",),
    )
    check_case(
        "interp-string-nested",
        BASE_MIN,
        {"OSWitness/Deploy/Interp2.lean": 'def s := s!"a {s!"b {Lean.ofReduceBool}"}"\n'},
        expect_ok=False,
        expect_substrings=("OSWitness/Deploy/Interp2.lean:1: banned token ofReduceBool",),
    )
    check_case(
        "untracked-new-file",
        BASE_MIN,
        {"OSWitness/Deploy/Untracked.lean": "theorem bad : True := by native_decide\n"},
        expect_ok=False,
        expect_substrings=("OSWitness/Deploy/Untracked.lean:1: banned token native_decide",),
        commit_changes=False,
    )
    check_case(
        "lean-test-file-exec-rejected",
        BASE_MIN,
        {"OSWitness/DeployTies/TacticTest.lean": "theorem bad : True := by bv_decide\n"},
        expect_ok=False,
        expect_substrings=("OSWitness/DeployTies/TacticTest.lean:1: banned token bv_decide",),
    )
    check_case(
        "lean-test-banned-name-list-ok",
        BASE_MIN,
        {
            "OSWitness/DeployTies/BannedList.lean": (
                "/-- Policy test: banned tactic names held as string literals. -/\n"
                'def bannedNames : List String := ["bv_decide", "native_decide", "ofReduceBool", "Lean.ofReduceBool"]\n'
                'def rawList : String := r#"bv_decide " native_decide ofReduceBool"#\n'
                'def interpText : String := s!"banned: bv_decide {{native_decide}} ofReduceBool"\n'
            )
        },
        expect_ok=True,
    )
    check_case(
        "comments-and-idents-ok",
        BASE_MIN,
        {
            "OSWitness/Deploy/Clean.lean": (
                "/-- No bv_decide, no native_decide, no ofReduceBool.\n"
                "  /- nested native_decide bv_decide -/ -/\n"
                "def no_bv_decide := 1 -- not bv_decide\n"
                "def bv_decide_free := 2\n"
                "def bv_decide' := 3\n"
                "def native_decide_ok := 4\n"
                "def ofReduceBoolName := 5\n"
                "def x' := 'a'\n"
                "def y'' := x'\n"
            )
        },
        expect_ok=True,
    )
    check_case(
        "preexisting-untouched-shifted-ok",
        {
            "OSWitness/Deploy/Legacy.lean": (
                "def a := 1\n"
                "theorem pre1 : True := by bv_decide\n"
                "def b := 2\n"
                "theorem pre2 := Lean.ofReduceBool\n"
            )
        },
        {
            "OSWitness/Deploy/Legacy.lean": (
                "def top0 := 0\n"
                "def top1 := 0\n"
                "def a := 1\n"
                "theorem pre1 : True := by bv_decide\n"
                "def mid := 3\n"
                "theorem pre2 := Lean.ofReduceBool\n"
                "def tail := 4\n"
            )
        },
        expect_ok=True,
    )
    check_case(
        "python-test-ignored-ok",
        BASE_MIN,
        {"tools/some_test.py": 'BANNED = ["bv_decide", "native_decide", "ofReduceBool"]\n'},
        expect_ok=True,
    )
    check_case(
        "invalid-base-fails-closed",
        BASE_MIN,
        {},
        expect_ok=False,
        expect_substrings=("cannot resolve base commit",),
        extra_base="deadbeef00000000000000000000000000000000",
    )

    print("OSW G-tactic plants: ALL 22 CASES PASSED")


if __name__ == "__main__":
    main()
