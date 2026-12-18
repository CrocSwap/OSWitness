"""Derive the kernel-sanitized EL0 profile, pinning the observation across CPUs."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SYS = Path("/sys/devices/system/cpu")
REGISTERS = [(crm, op) for crm in range(2, 8) for op in range(8)]
EXPECTED = "45efd7dd470dc9897336191ab6488b77515beecab7a64430b82cd7319e14041f"


def uniform(count, lines):
    if len(lines) != count:
        raise ValueError("missing processor")
    rows = []
    for cpu, line in enumerate(lines):
        fields = [int(x) for x in line.split()]
        if len(fields) != len(REGISTERS) + 4 or fields[-4] != cpu:
            raise ValueError("wrong processor or partial MRS record")
        fields.pop(-4)
        if any(x < 0 or x >= 1 << 64 for x in fields):
            raise ValueError("out-of-range register")
        rows.append(fields)
    if not rows or any(row != rows[0] for row in rows):
        raise ValueError("EL0 profile differs across processors")
    return rows[0]


def capture():
    possible = (SYS / "possible").read_text().strip()
    match = re.fullmatch("0-([0-9]+)", possible)
    if not match or (SYS / "online").read_text().strip() != possible:
        raise ValueError("require the complete contiguous CPU set")
    count = int(match[1]) + 1
    with tempfile.TemporaryDirectory() as tmp:
        # Each iteration in read.c already pins and checks its CPU before and after.
        snippets = ['uint64_t reg;']
        for crm, op in REGISTERS:
            snippets.append(f'__asm__ volatile("mrs %0, S3_0_C0_C{crm}_{op}" : "=r"(reg));')
            snippets.append('printf("%" PRIu64 " ", reg);')
        (Path(tmp) / "el0.inc").write_text("\n".join(snippets))
        exe = Path(tmp) / "read"
        subprocess.run(["/usr/bin/cc", "-Wall", "-Werror", "-DOSW_PROFILE", "-I", tmp,
                        "-o", exe, ROOT / "deploy/checks/IDVIEW/read.c"], check=True,
                       timeout=10, env={"PATH": "/usr/bin:/bin"})
        output = subprocess.check_output([exe, str(count)], timeout=10, text=True, env={})
    values = uniform(count, output.splitlines())
    midrs = [int((SYS / f"cpu{i}/regs/identification/midr_el1").read_text(), 16)
             for i in range(count)]
    return dict(midrs=midrs, view=values[-3:], ids=values[:-3])


def canonical(profile):
    return (json.dumps(profile, sort_keys=True, separators=(",", ":")) + "\n").encode()


def checked(profile):
    if sha256(canonical(profile)).hexdigest() != EXPECTED:
        raise ValueError("deployment profile drift")
    return profile


def module(profile):
    checked(profile)
    ctr, dczid, cntfrq = profile["view"]
    lines = ["module", "public import IsaWitness.Chip.Interface.DeploymentProfile",
             "@[expose] public section", "namespace OSWitness.Generated", "open IsaWitness.Chip.GB10",
             "def idValue (crm op : Nat) : BitVec 64 :=", "  match crm, op with"]
    for (crm, op), value in zip(REGISTERS, profile["ids"], strict=True):
        if value:
            lines.append(f"  | {crm}, {op} => 0x{value:x}#64")
    lines += ["  | _, _ => 0#64",
              f"def el0 : El0Profile := ⟨{ctr}#64, {dczid}#64, {cntfrq}#64⟩",
              "def ctr := el0.ctr", "def dczid := el0.dczid", "def cntfrq := el0.cntfrq",
              "end OSWitness.Generated", "end", ""]
    return "\n".join(lines).encode()


def checks(profile):
    checked(profile)
    lines = ["module", "import OSWitness.Generated.Profile", "open IsaWitness.Chip.GB10",
             f"example : cpuIds.length = {len(profile['midrs'])} := by decide +kernel"]
    for i, value in enumerate(profile["midrs"]):
        lines.append(f"example : physicalMidr {i} = some {value}#64 := by decide +kernel")
    lines += [""]
    return "\n".join(lines).encode()
