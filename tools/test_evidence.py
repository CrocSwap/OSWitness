"""Offline regression tests. Pass the unpacked original ledger root."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

source = Path(__file__).resolve().parents[1]
relative = Path("OSWitness/Linux/Ledger")
with tempfile.TemporaryDirectory() as name:
    root = Path(name)
    (root / "tools").mkdir()
    check = root / "tools/verify_evidence.py"
    shutil.copyfile(source / "tools" / check.name, check)
    archived = root / "archive"
    shutil.copytree(Path(sys.argv[1]) / relative, archived / relative)
    shutil.copytree(source / relative, root / relative)

    def run(label, fail=True):
        result = subprocess.run([sys.executable, "-I", check, archived], capture_output=True)
        if (result.returncode != 0) != fail:
            raise RuntimeError((label, result.stdout, result.stderr))
        print("PASS", label)

    host = Path("deploy/hosts/gb10/premises.tsv")
    for src, dst in ((source, root), (Path(sys.argv[1]), archived)):
        (dst / host).parent.mkdir(parents=True)
        shutil.copyfile(src / host, dst / host)
    run("baseline", False)
    for label, name, target, replacement in (
        ("host citation", root / host, "/D-VHE/3]", "/D-VHE/5]"),
        ("host verdict", root / host, "accepted (Doug D2633", "rejected (Doug D2633"),
        ("host unsigned citation", root / host, "accepted (Doug D2633", "accepted (Doug D2634"),
        ("host evidence", archived / host, "pending", "accepted"),
    ):
        original = name.read_text()
        name.write_text(original.replace(target, replacement, 1))
        run(label)
        name.write_text(original)
    added = root / host
    text = added.read_text()
    row, = [l for l in text.splitlines() if l.startswith("D-SIMD-ENABLED\t")]
    for label, mutation in [
        ("added row missing", text.replace(row + "\n", "")),
        ("added row duplicate", text + row + "\n"),
        ("added row verdict", text.replace(row, row.replace("accepted (Doug D2879", "pending (Doug D2879"))),
        ("added row statement", text.replace(row, row.replace("FP/AdvSIMD is enabled", "FP is enabled"))),
        ("reopened row, statement", text.replace("The comparator card only reads", "The card only reads")),
        ("reopened row, old verdict", text.replace("pending (new limits, D3862); text before: accepted (Doug D3680;", "accepted (Doug D3680;")),
        ("unlisted row", text + row.replace("D-SIMD-ENABLED", "D-NEW", 1) + "\n"),
        ("archived row missing", "".join(text.splitlines(True)[:5] + text.splitlines(True)[6:])),
    ]:
        if mutation == text:
            raise RuntimeError("mutation without effect: " + label)
        added.write_text(mutation)
        run(label)
    added.write_text(text)
    path = root / relative / "faults.tsv"
    text = path.read_text()
    row, = [l for l in text.splitlines() if l.startswith("OSWitness.Linux.syncECs\t")]
    again, = [l for l in text.splitlines() if l.startswith("OSWitness.Linux.SilentSegv\t")]
    for label, mutation in [
        ("reopened ledger row, verdict", text.replace(row, row.replace("\tpending\t", "\taccepted\t"))),
        ("reopened ledger row missing", text.replace(row + "\n", "")),
        ("ledger row signed again, verdict", text.replace(again, again.replace("\taccepted\t", "\tpending\t"))),
        ("ledger row signed again, words", text.replace(again, again.replace("measured on GB10", "measured"))),
        ("ledger row signed again missing", text.replace(again + "\n", "")),
    ]:
        if mutation == text:
            raise RuntimeError("mutation without effect: " + label)
        path.write_text(mutation)
        run(label)
    path.write_text(text)
    path = root / relative / "signals.tsv"
    text = path.read_text()
    ref = "[v0.2/signals/OSWitness.Linux.frameBytes/2]"
    row, = [line for line in text.splitlines() if ref in line]
    fields = row.split("\t")
    fields[4] = "rejected" if fields[4] != "rejected" else "accepted"
    for label, mutation in [
        ("missing reference", text.replace(ref, "[citation unavailable]")),
        ("duplicate reference", text.replace(ref, ref + ref)),
        ("malformed", text.replace(ref, ref[:-1])),
        ("changed verdict", text.replace(row, "\t".join(fields))),
        ("duplicate row", text + row + "\n"),
        ("deleted row", text.replace(row + "\n", "")),
    ]:
        path.write_text(mutation)
        run(label)
    path.write_text(text)
    old = archived / relative / path.name
    data = old.read_bytes()
    old.unlink()
    run("missing table")
    old.write_bytes(data + b"!")
    run("altered record")
    old.write_bytes(data)
    extra = old.with_name("extra.tsv")
    extra.write_bytes(data)
    run("extra table")
    extra.unlink()
    run("restored", False)
    # A signed id may only move pending -> accepted.
    signed = root / relative / "provided.tsv"
    text = signed.read_text()
    row, = [l for l in text.splitlines() if l.startswith("OSWitness.Linux.vdsoSeqlockLoops\t")]
    fields = row.split("\t")
    fields[4] = "rejected"
    signed.write_text(text.replace(row, "\t".join(fields)))
    run("signed id, wrong verdict")
    signed.write_text(text)
    run("restored signed", False)
