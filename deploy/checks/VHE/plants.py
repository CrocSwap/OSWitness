#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
import functools
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
runner = runpy.run_path(str(HERE.parents[1] / "tools" / "host_plants.py"))["plant"]
CMD = "proc/cmdline"
BOOT = "proc/sys/kernel/random/boot_id"
CONFIG = "boot/config-7.0.0-1019-nvidia"
CPU = "sys/devices/system/cpu"
expected = runpy.run_path(str(HERE.parents[1] / "tools/host_view.py"))["read"]()["midrs"]
MIDS = [f"{CPU}/cpu{i}/regs/identification/midr_el1" for i in range(len(expected))]
KVM = "sys/class/misc/kvm/dev"
files = {CMD: "quiet splash\n", BOOT: "11111111-1111-1111-1111-111111111111\n",
         "proc/sys/kernel/osrelease": "7.0.0-1019-nvidia\n", KVM: "10:232\n",
         CONFIG: 'CONFIG_CMDLINE="console=ttyAMA0"\nCONFIG_CMDLINE_FROM_BOOTLOADER=y\nCONFIG_KVM=y\nCONFIG_BOOT_CONFIG=y\n',
         "proc/bootconfig": "", f"{CPU}/online": f"0-{len(expected)-1}\n"}
files["proc/version_signature"] = "Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14\n"
files.update({m: f"{expected[i]:#018x}\n" for i, m in enumerate(MIDS)})
plant = functools.partial(runner, HERE / "linux.py", files)
plant("gb10", "PASS")
plant("missing-registration", pre={KVM: None})
plant("wrong-device", pre={KVM: "10:233"})
plant("other-kernel", pre={"proc/sys/kernel/osrelease": "7.0.1"})
plant("forced-cmdline", pre={CONFIG: files[CONFIG] + "CONFIG_CMDLINE_FORCE=y\n"})
plant("empty-command", pre={CMD: ""})
plant("long-line-ok", "PASS", pre={CMD: "quiet " + "x" * 2040 + "\n"})
plant("cut-line", pre={CMD: "quiet " + "x" * 2041 + "\n"})
plant("cut-line-spaces", pre={CMD: "quiet" + " " * 2042 + "\n"})
plant("protected", pre={CMD: "quiet kvm-arm.mode=protected"})
plant("nvhe", pre={CMD: "kvm_arm.mode=nvhe"})
plant("vh-override", pre={CMD: "id_aa64mmfr1.vh=0"})
plant("hvhe-override", pre={CMD: "arm64_sw.hvhe=1"})
plant("bootconfig", pre={"proc/bootconfig": "kernel.foo=1"})
plant("offline", pre={f"{CPU}/online": f"0-{len(expected)-2}"})
plant("unknown-last", pre={MIDS[-1]: hex(expected[-1] ^ 1)})
plant("missing-mid", during={MIDS[7]: None})
plant("new-boot", during={BOOT: files[BOOT].replace("1", "2")})
plant("midr-swap", during={MIDS[-1]: hex(next(m for m in expected if m != expected[-1]))})
plant("missing-signature", pre={"proc/version_signature": None})
plant("same-release-other-upload", pre={"proc/version_signature": files["proc/version_signature"].replace("24.04.2", "24.04.1")})
plant("signature-exit", during={"proc/version_signature": "Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.15"})
