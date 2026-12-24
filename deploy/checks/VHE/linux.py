#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D-VHE, GB10. Repeat the unprivileged boot evidence in the archived D-VHE record (1)-(4).
The live misc registration in sysfs witnesses kvm_init on this boot (stronger
than a /dev node alone). With pKVM excluded this requires all CPUs to have
started at EL2. Both MIDRs implement VH. With no overrides finalise_el2
selects VHE. /proc/cmdline shows at most 2047 bytes of the boot line, but the
kernel reads these overrides from the whole line, so a longer line can hide one;
a line that may be cut is refused.
Persistence to host EL0 relies on the row's kernel analysis (5).
/boot/config-* is the pinned package's on-disk config, not a live read.
No direct HCR read or claim about SCR_EL3. Trust the pinned kernel, firmware,
real proc/sys/boot mounts and supervisor (including between samples).
"""
import argparse
import json
import re
import runpy
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent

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
    require(re.fullmatch(r"[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}", boot), "boot ID")
    require(read("proc/sys/kernel/osrelease").strip() == KERNEL, KERNEL)
    # Ubuntu uploads can share osrelease. Bind the live kernel to the
    # source upload used in D-VHE and D-TLBMAINT before relying on it.
    require(read("proc/version_signature").strip() == SIGNATURE, SIGNATURE)
    config = read(f"boot/config-{KERNEL}").splitlines()
    require({'CONFIG_CMDLINE="console=ttyAMA0"', 'CONFIG_CMDLINE_FROM_BOOTLOADER=y',
             'CONFIG_KVM=y', 'CONFIG_BOOT_CONFIG=y'} <= set(config)
            and not any(s.startswith(("CONFIG_CMDLINE_FORCE=", "CONFIG_CMDLINE_EXTEND=",
                                      "CONFIG_BOOT_CONFIG_EMBED=", "CONFIG_BOOT_CONFIG_FORCE="))
                        for s in config), "pinned kernel boot options")
    raw = read("proc/cmdline")
    # The kernel keeps at most 2047 bytes here, but reads the overrides from the whole boot line.
    require(len(raw.removesuffix("\n").encode()) < 2047, "boot line not cut")
    cmd = raw.strip()
    line = cmd.lower().replace("-", "_")
    require(cmd and not any(key in line for key in ("kvm_arm", "id_aa64mmfr1", "arm64_sw", "nvhe", "hvhe")),
            "no VHE overrides")
    require(read("proc/bootconfig") == "", "empty bootconfig")
    require(read("sys/class/misc/kvm/dev").strip() == "10:232", "KVM registered (EL2 boot)")
    cpu = "sys/devices/system/cpu"
    expected = runpy.run_path(str(HERE.parents[1] / "tools/host_view.py"))["read"]()["midrs"]
    require(read(f"{cpu}/online").strip() == f"0-{len(expected)-1}", "GB10 CPUs online")
    mids = [read(f"{cpu}/cpu{i}/regs/identification/midr_el1").strip() for i in range(len(expected))]
    require(all(re.fullmatch(r"0x[0-9a-f]+", m) for m in mids) and
            [int(m, 16) for m in mids] == expected, "physical processor IDs per slot")
    return dict(boot=boot, cmdline=cmd, midrs=mids)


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
