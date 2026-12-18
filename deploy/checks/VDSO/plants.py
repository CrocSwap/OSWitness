#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
import functools
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
runner = runpy.run_path(str(HERE.parents[1] / "tools" / "host_plants.py"))["plant"]
BOOT = "proc/sys/kernel/random/boot_id"
SIG = "proc/version_signature"
files = {BOOT: "11111111-1111-1111-1111-111111111111\n", "proc/sys/kernel/osrelease": "7.0.0-1019-nvidia\n",
         SIG: "Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14\n"}
IMG = (HERE.parents[1] / "hosts/gb10/evidence" / "vdso" / "vdso-7.0.0-1019-nvidia.so").read_bytes()
MAPS = "proc/self/maps"
MEM = "proc/self/mem"
files[MAPS] = "00400000-00401000 r-xp 00000000 00:00 0 /bin/x\n00001000-00003000 r-xp 00000000 00:00 0  [vdso]\n"
files[MEM] = b"\0" * 0x1000 + IMG
plant = functools.partial(runner, HERE / "linux.py", files)
plant("gb10", "PASS")
plant("other-kernel", pre={"proc/sys/kernel/osrelease": "7.0.0-1020-nvidia"})
plant("same-release-other-upload", pre={SIG: files[SIG].replace("24.04.2", "24.04.1")})
plant("missing-signature", pre={SIG: None})
plant("new-boot", during={BOOT: files[BOOT].replace("1", "2")})
plant("signature-exit", during={SIG: files[SIG].replace("7.0.14", "7.0.15")})
plant("vdso-one-byte", pre={MEM: files[MEM][:0x1100] + bytes([files[MEM][0x1100] ^ 1]) + files[MEM][0x1101:]})
plant("vdso-missing", pre={MAPS: files[MAPS].replace("[vdso]", "[vvar]")})
plant("vdso-size", pre={MAPS: files[MAPS].replace("00001000-00003000", "00001000-00004000")})
plant("vdso-two", pre={MAPS: files[MAPS] + "00005000-00007000 r-xp 00000000 00:00 0  [vdso]\n"})
