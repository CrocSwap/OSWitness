"""Ledger lane: tighten citations of the form 'path symbol' (no line) to 'path:N symbol', where N is the line of the
symbol's definition in the pinned source (function definition, SYSCALL_DEFINE, struct, or #define). Only unambiguous
single matches are filled; everything else is left as written and listed."""
import re, os, sys
src = os.path.expanduser("~/fleet/src/linux-nvidia-7.0.0-1019/src")
files = sys.argv[1:]
REF = re.compile(r"(?<![\w/.-])((?:arch|mm|kernel|fs|include|drivers|net|lib)/[\w./-]+\.[chS])(?!:)\s+(?:(struct)\s+)?([A-Za-z_]\w+)")
def find(path, sym, struct):
    p = os.path.join(src, path)
    if not os.path.exists(p): return None
    L = open(p, errors="replace").read().splitlines()
    if struct: pats = [re.compile(r"^struct\s+" + sym + r"\s*\{")]
    else: pats = [re.compile(r"^(?:static\s+|inline\s+|noinline\s+|__\w+\s+|\w+\s+)*[\w\s\*]*\b" + sym + r"\s*\([^;]*$"),
                  re.compile(r"^SYSCALL_DEFINE\d\(" + sym + r"\b"), re.compile(r"^#define\s+" + sym + r"\b")]
    hits = [i + 1 for i, l in enumerate(L) for pat in pats if pat.match(l)]
    return hits[0] if len(set(hits)) == 1 else None
for f in files:
    L = open(f).read().splitlines(); n = left = 0
    for i, l in enumerate(L[1:], 1):
        c = l.split("\t")
        def sub(m):
            global n, left
            path, st, sym = m.group(1), m.group(2), m.group(3)
            ln = find(path, sym, st)
            if ln: n += 1; return f"{path}:{ln} {st + ' ' if st else ''}{sym}"
            left += 1; return m.group(0)
        c[2] = REF.sub(sub, c[2]); L[i] = "\t".join(c)
    open(f, "w").write("\n".join(L) + "\n"); print(f, "filled", n, "left", left)
