#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Record every regular file beneath deploy/ except the lock itself."""
from hashlib import sha256
from pathlib import Path

def render(root):
    out = ["kind\tpath\tsha256\n"]
    for path in sorted(root.rglob("*")):
        if path.is_symlink():
            raise ValueError(f"symlink in deployment library: {path}")
        if path.is_dir() or path == root / "lock.tsv":
            continue
        if not path.is_file() or "__pycache__" in path.parts:
            raise ValueError(f"unexpected deployment file: {path}")
        out.append(f"file\t{path.relative_to(root)}\t{sha256(path.read_bytes()).hexdigest()}\n")
    return "".join(out)

if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    (root / "lock.tsv").write_text(render(root))
