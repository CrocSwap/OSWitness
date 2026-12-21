#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
import functools
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
runner = runpy.run_path(str(HERE.parents[1] / "tools" / "host_plants.py"))["plant"]
BOOT = "proc/sys/kernel/random/boot_id"
REL = "proc/sys/kernel/osrelease"
SIG = "proc/version_signature"
CPU = "proc/cpuinfo"
FEAT = "fp asimd evtstrm aes pmull sha1 sha2 crc32 atomics fphp asimdhp cpuid asimdrdm jscvt fcma lrcpc dcpop sha3 sm3 sm4 asimddp sha512 sve"

def cpuinfo(feats_list):
    return "\n\n".join(f"processor\t: {i}\nFeatures\t: {f}" for i, f in enumerate(feats_list)) + "\n"

files = {
    BOOT: "11111111-1111-1111-1111-111111111111\n",
    REL: "7.0.0-1019-nvidia\n",
    SIG: "Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14\n",
    CPU: cpuinfo([FEAT] * 20),
}
plant = functools.partial(runner, HERE / "linux.py", files)
plant("gb10", "PASS")
plant("missing-fp", pre={CPU: cpuinfo([FEAT] * 19 + [FEAT.replace("fp ", "")])})
plant("missing-asimd", pre={CPU: cpuinfo([FEAT] * 19 + [FEAT.replace("asimd ", "")])})
plant("sme-present", pre={CPU: cpuinfo([FEAT] * 19 + [FEAT + " sme"])})
plant("sme2-present", pre={CPU: cpuinfo([FEAT] * 19 + [FEAT + " sme2"])})
plant("wrong-cpu-count", pre={CPU: cpuinfo([FEAT] * 19)})
plant("other-kernel", pre={REL: "7.0.1-nvidia\n"})
plant("other-signature", pre={SIG: "Ubuntu 7.0.0-1019.19~24.04.1-nvidia 7.0.14\n"})
plant("missing-boot", pre={BOOT: None})
plant("new-boot", during={BOOT: "22222222-2222-2222-2222-222222222222\n"})
plant("features-changed", during={CPU: cpuinfo([FEAT + " bf16"] * 20)})
