"""Compare the allocated sections of the in-memory vDSO dump (itself an ELF) with the packaged vdso.so, by name."""
import struct, sys, hashlib
def secs(b):
    shoff = struct.unpack_from("<Q", b, 0x28)[0]; shentsize, shnum, shstrndx = struct.unpack_from("<HHH", b, 0x3A)
    hdr = [struct.unpack_from("<IIQQQQIIQQ", b, shoff + i * shentsize) for i in range(shnum)]
    stro = hdr[shstrndx][4]
    out = {}
    for name, typ, flags, addr, off, size, *_ in hdr:
        n = b[stro + name: b.index(b"\0", stro + name)].decode()
        if flags & 2 and typ != 8: out[n] = (addr, b[off: off + size])  # SHF_ALLOC, not NOBITS
    return out
mem, pkg = open(sys.argv[1], "rb").read(), open(sys.argv[2], "rb").read()
a, b = secs(mem), secs(pkg)
ok = True
for n in sorted(set(a) | set(b)):
    if n not in a or n not in b: print(f"{n:24s} only in {'memory' if n in a else 'package'}"); ok = False; continue
    same = a[n] == b[n]
    ok &= same
    print(f"{n:24s} addr {a[n][0]:#06x} size {len(a[n][1]):5d} {'IDENTICAL' if same else 'DIFFERS (addr %#x size %d in package)' % (b[n][0], len(b[n][1]))}")
print("ALL ALLOCATED SECTIONS IDENTICAL" if ok else "DIFFERENCES ABOVE")

# Are all .text differences inside alternative sites? struct alt_instr {s32 orig_offset; s32 alt_offset; u16 cpucap; u8 orig_len; u8 alt_len;} (arch/arm64/include/asm/alternative-macros.h)
taddr, tm = a[".text"]; tp = b[".text"][1]; aaddr, alt = a[".altinstructions"]
sites = []
for k in range(len(alt) // 12):
    oo, ao, cap, ol, al = struct.unpack_from("<iiHBB", alt, 12 * k)
    orig = aaddr + 12 * k + oo; repl = aaddr + 12 * k + 4 + ao
    sites.append((orig, ol, cap, repl, al))
diff = [taddr + i for i in range(len(tm)) if tm[i] != tp[i]]
inside = [d for d in diff if any(o <= d < o + l for o, l, *_ in sites)]
print(f"{len(sites)} alternative sites:", ", ".join(f"orig {o:#x} len {l} cap {c} repl {r:#x}" for o, l, c, r, _ in sites))
print(f".text differing bytes: {len(diff)}; inside alternative sites: {len(inside)}; outside: {len(diff) - len(inside)}")
# each patched site should equal the replacement bytes (same length case)
pk = mem
for o, l, c, r, al in sites:
    cur = tm[o - taddr: o - taddr + l]; pkg = tp[o - taddr: o - taddr + l]
    # replacement bytes live in .altinstr_replacement, which is not allocated in the stripped image; report state only
    print(f"  site {o:#x}: {'patched' if cur != pkg else 'unpatched (default kept)'}")
