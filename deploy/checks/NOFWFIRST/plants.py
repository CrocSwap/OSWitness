#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
import functools
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
runner = runpy.run_path(str(HERE.parents[1] / "tools" / "host_plants.py"))["plant"]
T = "sys/firmware/acpi/tables"
D = "sys/bus/platform/drivers/sdei"
P = "sys/bus/platform/devices"
files = {f"{T}/{n}": "" for n in ("APIC", "FACP", "DSDT", "SSDT1", "dynamic/SSDT2")}
files.update({f"{D}/{n}": "" for n in ("bind", "unbind", "uevent")})
files[f"{P}/serial"] = ""
plant = functools.partial(runner, HERE / "linux.py", files)
plant("quiet", "PASS")
plant("hest", pre={f"{T}/HEST": ""})
plant("sdei", pre={f"{T}/SDEI": ""})
plant("dynamic-hest", during={f"{T}/dynamic/HEST1": ""})
plant("numbered-sdei", pre={f"{T}/SDEI2": ""})
plant("partial-acpi", pre={f"{T}/FACP": None})
plant("partial-driver", pre={f"{D}/bind": None})
plant("bound", during={f"{D}/ARM0001:00": ""})
plant("ghes", pre={f"{P}/GHES.0": ""})
plant("sdei-platform", pre={f"{P}/sdei": ""})
plant("no-devices", pre={f"{P}/serial": None})
plant("firmware-sdei", pre={"sys/firmware/sdei": ""})
plant("table-change", during={f"{T}/dynamic/SSDT3": ""})
