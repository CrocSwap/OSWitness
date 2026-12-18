"""Resolve every v0.2 citation without adding deployment data to the source tree."""
from pathlib import Path
import argparse
import hashlib
import re

LEDGER = Path("OSWitness/Linux/Ledger")
REF = re.compile(r"\[v0\.2/(\w+)/([.\w]+)/([0-9]+)\]")
KEYS = "f07ab6d6dcb97e33d32d32c29c6e53e0bcb90260ae98719ac03e0b5985f66a19"
ARCHIVE = "19953e099e1300af2d048cb5a17f1c6c8261e7234f08b3de87d7ec65acf2f6b6"


def archive(root):
    """Hash paths and lengths as well as contents. Reject extra and missing records."""
    h = hashlib.sha256()
    files = {}
    for path in sorted((root / LEDGER).glob("*.tsv")):
        if path.is_symlink():
            raise ValueError(path)
        data = path.read_bytes()
        h.update(path.name.encode() + b"\0" + len(data).to_bytes(8, "big") + data)
        files[path.name] = data.decode().splitlines()[1:]
    return h.hexdigest(), files


def verify(root, show=None):
    digest, files = archive(root)
    if digest != ARCHIVE:
        raise ValueError("incorrect evidence bundle")
    keys = set()
    hits = []
    ledger = Path(__file__).resolve().parents[1] / LEDGER
    if any(p.is_symlink() for p in ledger.glob("*.tsv")):
        raise ValueError("linked ledger")
    if {p.name for p in ledger.glob("*.tsv")} != set(files):
        raise ValueError("wrong ledger table set")
    for name, original in files.items():
        old = {l.split("\t")[0]: l.split("\t") for l in original}
        if len(old) != len(original):
            raise ValueError("duplicate archived row")
        seen = set()
        for line in (ledger / name).read_text().splitlines()[1:]:
            cells = line.split("\t")
            if cells[0] in seen:
                raise ValueError("duplicate clause")
            seen.add(cells[0])
            for i, field in enumerate(cells):
                if "[v0.2" not in field:
                    continue
                if field.count("[v0.2") != 1:
                    raise ValueError("ambiguous citation")
                ref, = REF.findall(field)
                if ref != (Path(name).stem, cells[0], str(i)):
                    raise ValueError("wrong evidence key")
                value = old[cells[0]][i]
                if not value or old[cells[0]][3:5] != cells[3:5]:
                    raise ValueError("missing evidence or changed verdict")
                if cells[0] == show:
                    hits.append((i, value))
                keys.add((name, cells[0], i))
    if hashlib.sha256(repr(sorted(keys)).encode()).hexdigest() != KEYS:
        raise ValueError("incomplete or unexpected citations")
    if show and not hits:
        raise ValueError("no matching references")
    for i, value in hits:
        print(i, value)
    print("Verified", len(keys), "archived fields")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("--show", help="print archived fields for this exact clause")
    a = p.parse_args()
    verify(a.archive, a.show)
