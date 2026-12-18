#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D-NOFWFIRST, GB10. Repeat the ACPI and device census from premises.tsv.
Inspect dynamic tables and numbered duplicates too. Require positive evidence
of the ACPI and driver directories. Trust real sysfs and root between samples.
Kernel-first RAS and survivable SError are outside this check.
"""
import argparse
import json
import sys
from pathlib import Path


def sample(root):
    def names(path):
        print(f"NODE /{path}")
        return {entry.name for entry in (root / path).iterdir()}

    tables = "sys/firmware/acpi/tables"
    static = names(tables)
    dynamic = names(tables + "/dynamic")
    if not {"APIC", "FACP", "DSDT"} <= static:
        raise ValueError("incomplete ACPI table view")
    for name in static | dynamic:
        if name.upper().startswith(("HEST", "SDEI")):
            raise ValueError(f"firmware-first table {name}")
    print("PASS no HEST or SDEI tables")
    driver = names("sys/bus/platform/drivers/sdei")
    if not {"bind", "unbind", "uevent"} <= driver or driver - {"bind", "unbind", "uevent", "module"}:
        raise ValueError(f"incomplete or bound SDEI driver {sorted(driver)}")
    devices = names("sys/bus/platform/devices")
    if not devices or any("ghes" in n.lower() or "sdei" in n.lower() for n in devices):
        raise ValueError("empty platform census or GHES/SDEI device")
    if "sdei" in names("sys/firmware"):
        raise ValueError("SDEI firmware interface")
    print("PASS no bound SDEI or GHES device")
    return dict(static=sorted(static), dynamic=sorted(dynamic), driver=sorted(driver))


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
