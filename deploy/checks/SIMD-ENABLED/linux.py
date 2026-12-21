#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D-SIMD-ENABLED host half, Linux on GB10 (D2879). FP/AdvSIMD enabled for EL0 and not lazily trapped.
CHECKED at launch and exit, same boot: the running kernel is the pinned upload whose source the row's
evidence analyses (osrelease 7.0.0-1019-nvidia, version_signature 'Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14'),
all 20 GB10 CPUs report both 'fp' and 'asimd' in /proc/cpuinfo, and no CPU reports 'sme' (non-streaming).
TRUSTED, not checked here: the kernel FPSIMD eager-restore path itself (arch/arm64/kernel/fpsimd.c:
fpsimd_restore_current_state / fpsimd_bind_task_to_cpu / task_fpsimd_load setting CPACR_EL1.FPEN=0b11
or CPTR_EL2.FPEN=0b11 under VHE before ret_to_user; arch/arm64/include/asm/el2_setup.h clearing
CPTR_EL2.TFP=0 at EL2 boot), EL3 firmware setting CPTR_EL3.TFP=0, real proc mounts, and the supervisor
between samples.
"""
import argparse
import json
import sys
from pathlib import Path

KERNEL = "7.0.0-1019-nvidia"
SIGNATURE = "Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14"


def sample(root):
    def read(path):
        print(f"NODE /{path}")
        return (root / path).read_text()

    def require(ok, label):
        if not ok:
            raise ValueError(label)
        print(f"PASS {label}")

    boot = read("proc/sys/kernel/random/boot_id").strip()
    require(len(boot) == 36 and boot.count("-") == 4, "boot ID")
    require(read("proc/sys/kernel/osrelease").strip() == KERNEL, KERNEL)
    require(read("proc/version_signature").strip() == SIGNATURE, SIGNATURE)
    info = read("proc/cpuinfo")
    procs = [l for l in info.splitlines() if l.startswith("processor")]
    feats = [l.split(":", 1)[1].split() for l in info.splitlines() if l.startswith("Features")]
    require(len(procs) == 20 and len(feats) == 20, "20 CPUs listed")
    require(all("fp" in fs and "asimd" in fs for fs in feats), "all 20 CPUs report fp and asimd")
    require(not any(f == "sme" or f.startswith("sme") for fs in feats for f in fs),
            "no CPU reports SME (non-streaming)")
    return dict(boot=boot, features=sorted({" ".join(fs) for fs in feats}))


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
