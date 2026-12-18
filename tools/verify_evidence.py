"""Resolve every v0.2 citation without adding deployment data to the source tree."""
from pathlib import Path
import argparse
import hashlib
import re

LEDGER = Path("OSWitness/Linux/Ledger")
REF = re.compile(r"\[v0\.2/(\w+)/([.\w]+)/([0-9]+)\]")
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
    count, hits = 0, 0
    for name, original in files.items():
        old = {l.split("\t")[0]: l.split("\t") for l in original}
        if len(old) != len(original):
            raise ValueError("duplicate archived row")
        for line in (Path(__file__).resolve().parents[1] / LEDGER / name).read_text().splitlines()[1:]:
            cells = line.split("\t")
            for i, field in enumerate(cells):
                if "[v0.2/" not in field:
                    continue
                ref, = REF.findall(field)
                if ref != (Path(name).stem, cells[0], str(i)):
                    raise ValueError("wrong evidence key")
                value = old[cells[0]][i]
                if not value or old[cells[0]][3:5] != cells[3:5]:
                    raise ValueError("missing evidence or changed verdict")
                if cells[0] == show:
                    print(i, value)
                    hits += 1
                count += 1
    if not count or (show and not hits):
        raise ValueError("no matching references")
    print("Verified", count, "archived fields")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("--show", help="print archived fields for this exact clause")
    a = p.parse_args()
    verify(a.archive, a.show)
