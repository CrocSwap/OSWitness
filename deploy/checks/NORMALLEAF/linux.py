#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D-NORMALLEAF host half, Linux on GB10 (D2461 P3b). User leaves are Normal memory.
CHECKED at launch and exit, same boot: the running kernel is the pinned upload whose source the row's
evidence analyses (osrelease 7.0.0-1019-nvidia, version_signature 'Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14'), and no CPU reports MTE in /proc/cpuinfo.
TRUSTED, not checked here: the kernel behaviour itself, from the row's source analysis of that upload
(tools/premises.tsv D-NORMALLEAF evidence), real proc mounts, and the supervisor between samples.
"""
import argparse
import json
import sys
from pathlib import Path

KERNEL = "7.0.0-1019-nvidia"
SIGNATURE = "Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14"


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
    info = read("proc/cpuinfo")
    procs = [l for l in info.splitlines() if l.startswith("processor")]
    feats = [l.split(":", 1)[1].split() for l in info.splitlines() if l.startswith("Features")]
    require(len(procs) == 20 and len(feats) == 20, "20 CPUs listed")
    require(not any(f.startswith("mte") for fs in feats for f in fs), "no CPU reports MTE (MAIR index 1 stays Normal)")
    seen["features"] = sorted({" ".join(fs) for fs in feats})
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
