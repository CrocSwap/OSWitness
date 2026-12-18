#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D-VDSO host half, Linux on GB10 (D2461 P3b). The kernel vDSO writes no system register and restores callee-saved state.
CHECKED at launch and exit, same boot: the running kernel is the pinned upload whose source the row's
evidence analyses (osrelease 7.0.0-1019-nvidia, version_signature 'Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14'), and the [vdso] mapped into this process is byte-identical (sha256) to the analysed image.
TRUSTED, not checked here: the kernel behaviour itself, from the row's source analysis of that upload
(tools/premises.tsv D-VDSO evidence), real proc mounts, and the supervisor between samples.
"""
import argparse
import json
import sys
from pathlib import Path

KERNEL = "7.0.0-1019-nvidia"
SIGNATURE = "Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14"
VDSO_SHA256 = "37cc48f20a583ec0afdb5ab0be912e061c08bb116d45dbcf123fe275256845ce"  # tools/evidence/vdso/vdso-7.0.0-1019-nvidia.so


def sample(root):
    def read(path, mode="r"):
        print(f"NODE /{path}")
        return (root / path).read_text() if mode == "r" else (root / path).read_bytes()

    def require(ok, label):
        if not ok:
            raise ValueError(label)
        print(f"PASS {label}")

    boot = read("proc/sys/kernel/random/boot_id").strip()
    require(len(boot) == 36 and boot.count("-") == 4, "boot ID")
    require(read("proc/sys/kernel/osrelease").strip() == KERNEL, KERNEL)
    require(read("proc/version_signature").strip() == SIGNATURE, SIGNATURE)
    seen = dict(boot=boot)
    import hashlib
    maps = [l.split() for l in read("proc/self/maps").splitlines() if l.rstrip().endswith("[vdso]")]
    require(len(maps) == 1, "one [vdso] mapping")
    lo, hi = (int(x, 16) for x in maps[0][0].split("-"))
    require(hi - lo == 8192, "[vdso] is 8192 bytes")
    print("NODE /proc/self/mem")
    with open(root / "proc/self/mem", "rb") as f:
        f.seek(lo)
        img = f.read(hi - lo)
    require(hashlib.sha256(img).hexdigest() == VDSO_SHA256, "the mapped vDSO is the analysed image")
    seen["vdso"] = VDSO_SHA256
    return seen


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path("/"))
    parser.add_argument("--phase", choices=("pre", "exit"), required=True)
    parser.add_argument("--state", type=Path, required=True)
    args = parser.parse_args()
    seen = sample(args.root)
    if args.phase == "pre":
        args.state.write_text(json.dumps(seen))
    elif json.loads(args.state.read_text()) != seen:
        raise ValueError("launch and exit samples differ")
    print("VERDICT PASS")


if __name__ == "__main__":
    try:
        main()
    except Exception as err:
        print(f"ERROR {err!r}")
        print("VERDICT FAIL")
        sys.exit(1)
