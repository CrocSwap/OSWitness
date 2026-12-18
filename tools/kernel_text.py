"""Recover the running kernel's mapped vDSO and derive the paired-load retry windows."""
from hashlib import sha256
from pathlib import Path
import struct

EXPECTED = "37cc48f20a583ec0afdb5ab0be912e061c08bb116d45dbcf123fe275256845ce"


def capture():
    span, = [line.split()[0] for line in Path("/proc/self/maps").read_text().splitlines()
             if line.endswith("[vdso]")]
    lo, hi = (int(x, 16) for x in span.split("-"))
    if hi - lo != 8192:
        raise ValueError("unexpected kernel text span")
    with open("/proc/self/mem", "rb", buffering=0) as mem:
        mem.seek(lo)
        data = mem.read(hi - lo)
    if sha256(data).hexdigest() != EXPECTED:
        raise ValueError("kernel text drift")
    return data


def windows(words):
    # Match B.NE backwards to the first LDR. Two additional retry paths on
    # this kernel use scalar loads only and are outside the paired-load claim.
    out = []
    for end, word in enumerate(words):
        if word & 0xff00001f != 0x54000001:
            continue
        disp = (word >> 5) & ((1 << 19) - 1)
        start = end + disp - (1 << 19)
        if not 0 <= start < end or words[start] & 0xbfc00000 != 0xb9400000:
            continue
        barriers = [i for i in range(start, end) if words[i] == 0xd50339bf]
        if len(barriers) != 2:
            continue
        first, second = barriers
        pairs, singles, unknown = [], [], []
        for i in range(first + 1, second):
            w = words[i]
            if w & 0x7fc00000 == 0x29400000:
                pairs.append(4 * i)
            elif w & 0xbfc00000 == 0xb9400000:
                singles.append(4 * i)
            elif w & 0x0a000000 == 0x08000000:
                unknown.append(i)
        if not pairs:
            continue
        last, = [i for i in range(second + 1, end) if words[i] & 0xbfc00000 == 0xb9400000]
        if unknown or (words[start] ^ words[last]) & 0xc03fffe0:
            raise ValueError("unexpected access between barriers or mismatched sequence read")
        out.append((start * 4, first * 4, pairs, singles, second * 4, last * 4, end * 4))
    if len(out) != 5:
        raise ValueError("paired-load window count")
    return out


def module(data):
    if len(data) != 8192 or sha256(data).hexdigest() != EXPECTED:
        raise ValueError("unrecognized kernel image")
    words = struct.unpack("<2048I", data)
    rows = windows(words)
    literals = [f"0x{w:08x}#32" for w in words]
    if b"".join(int(x.split("#")[0], 16).to_bytes(4, "little") for x in literals) != data:
        raise ValueError("kernel word round trip")
    lines = ["module", "@[expose] public section", "namespace OSWitness.Generated",
             "def words : List (BitVec 32) := ["]
    lines += ["  " + ", ".join(literals[i:i+6]) + ("," if i+6 < len(words) else "")
              for i in range(0, len(words), 6)]
    lines += ["]", "def windows {α : Type} (mk : Nat → Nat → List Nat → List Nat → Nat → Nat → Nat → α) : List α :=",
              "  [" + ",\n   ".join("mk " + " ".join(map(str, r)) for r in rows) + "]",
              "end OSWitness.Generated", "end", ""]
    return "\n".join(lines).encode()
