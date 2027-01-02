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
T = "sys/kernel/mm/transparent_hugepage/"
MAIN, SMALL, BIG, MOUNTS = T + "shmem_enabled", T + "hugepages-64kB/shmem_enabled", T + "hugepages-2048kB/shmem_enabled", "proc/self/mounts"
files |= {MAIN: "always within_size advise [never] deny force\n", SMALL: "always inherit within_size advise [never]\n",
          BIG: "always [inherit] within_size advise never\n", MOUNTS: "tmpfs /dev/shm tmpfs rw,nosuid,nodev,inode64 0 0\n"}
plant = functools.partial(runner, HERE / "linux.py", files)
plant("gb10", "PASS")
plant("other-kernel", pre={"proc/sys/kernel/osrelease": "7.0.0-1020-nvidia"})
plant("same-release-other-upload", pre={SIG: files[SIG].replace("24.04.2", "24.04.1")})
plant("missing-signature", pre={SIG: None})
plant("shared-blocks-denied", "PASS", pre={MAIN: "always within_size advise never [deny] force\n"})
plant("shared-blocks-within-size", pre={MAIN: "always [within_size] advise never deny force\n"})
plant("shared-blocks-forced", pre={MAIN: "always within_size advise never deny [force]\n"})
plant("one-size-on-while-main-says-never", pre={SMALL: "[always] inherit within_size advise never\n"})
plant("one-size-on-request", pre={BIG: "always inherit within_size [advise] never\n"})
plant("tmpfs-mounted-huge", pre={MOUNTS: "tmpfs /dev/shm tmpfs rw 0 0\nx /mnt/x tmpfs rw,huge=within_size,inode64 0 0\n"})
plant("tmpfs-mounted-huge-never", "PASS", pre={MOUNTS: "x /mnt/x tmpfs rw,huge=never 0 0\n"})
plant("switch-missing", pre={MAIN: None})
plant("mounts-missing", pre={MOUNTS: None})
plant("size-switched-on-during-run", during={SMALL: "always inherit [within_size] advise never\n"})
plant("new-boot", during={BOOT: files[BOOT].replace("1", "2")})
plant("signature-exit", during={SIG: files[SIG].replace("7.0.14", "7.0.15")})
