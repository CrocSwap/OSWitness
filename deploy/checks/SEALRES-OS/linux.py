#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D-SEALRES host half, Linux on GB10 (D2461 P3b). VM_LOCKED pages of a live VMA stay resident (the OS half of D-SEALRES).
CHECKED at launch and exit, same boot: the running kernel is the pinned upload whose source the row's
evidence analyses (osrelease 7.0.0-1019-nvidia, version_signature 'Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14').
Also, at launch and exit, unchanged: Linux forms no large block of shared memory by itself (the main switch, each size, no
tmpfs mount with huge=, as seen by this process). When such a block is split, its pages lose the lock's protection until the
next access (mm/huge_memory.c:3344-3352), and shared memory can then go to swap.
NOT checked: that no process which maps the memory calls madvise(MADV_COLLAPSE), that no such block was formed before the
switches were off, and mounts that this process doesn't see.
TRUSTED, not checked here: the kernel behaviour itself, from the row's source analysis of that upload
(tools/premises.tsv D-SEALRES evidence), real proc mounts, and the supervisor between samples.
"""
import argparse
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import hostlimits  # noqa: E402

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
    lines, blocks = hostlimits.shared_blocks_off(str(root))
    for ok, label in lines:
        require(ok, label)
    seen = dict(boot=boot, blocks=blocks)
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
