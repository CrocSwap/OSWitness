#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D-LINUXMAP-PAGES-ALL host check, Linux on GB10 (Doug D2930).
CHECKED at launch and exit, same boot: the running kernel is the pinned upload whose
ordinary-VMA and [vvar]/[vdso] System RAM backing (D2403 root-check + D2407 census +
lib/vdso/datastore.c) is analysed in D-LINUXMAP-PAGES-ALL (osrelease 7.0.0-1019-nvidia,
version_signature 'Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14').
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
    return dict(boot=boot)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path("/"))
    parser.add_argument("--phase", choices=("pre", "exit"), required=True)
    parser.add_argument("--state", type=Path, required=True)
    args = parser.parse_args()
    try:
        seen = sample(args.root)
        if args.phase == "pre":
            args.state.write_text(json.dumps(seen))
        else:
            prev = json.loads(args.state.read_text())
            if seen != prev:
                raise ValueError(f"changed between pre and exit: {prev} -> {seen}")
            print("PASS same boot")
        print("VERDICT PASS")
        return 0
    except Exception as exc:
        print(f"FAIL {exc}")
        print("VERDICT FAIL")
        return 1


if __name__ == "__main__":
    sys.exit(main())
