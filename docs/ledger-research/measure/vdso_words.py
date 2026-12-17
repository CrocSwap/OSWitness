#!/usr/bin/env python3
"""Check OSWitness.Linux.vdsoImageWords (Linux/Vdso.lean) against the pinned vDSO text.

D2167 P3 (Lane CO, concurrency-5e08). The words, read little-endian, must equal
docs/ledger-research/measure/vdso-7.0.0-1019.bin byte for byte (8192 bytes, sha256 37cc48f2...45ce).
Run from the OSWitness root:  python3 -I docs/ledger-research/measure/vdso_words.py
"""
import hashlib, re, sys
src = open("OSWitness/Linux/Vdso.lean").read()
body = src[src.index("def vdsoImageWords"):src.index("def vdsoImage : List (BitVec 8)")]
ws = [int(x, 16) for x in re.findall(r"0x([0-9a-f]{8})#32", body)]
img = b"".join(w.to_bytes(4, "little") for w in ws)
binf = open("docs/ledger-research/measure/vdso-7.0.0-1019.bin", "rb").read()
sha = hashlib.sha256(binf).hexdigest()
ok = img == binf and len(ws) == 2048 and sha.startswith("37cc48f2") and sha.endswith("45ce")
print(len(ws), "words;", "bytes equal:", img == binf, "; bin sha256", sha)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
