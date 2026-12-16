"""D1657 static call-graph check. Roots: _start, preinit_array/init_array entries, and (sound mode, the default) every function referenced by an R_AARCH64_RELATIVE data relocation. Edges: bl/b/b.cond/cbz/tbz to a symbol,
and adr/adrp+add/ldr-literal address computations that land on a function start (address taken by reached code).
Report every loop-dependent API (lean_uv_*, uv_* except those the initializers use, event_loop_*, lean::lthread ctor,
task manager spawn) that is reached."""
import re, subprocess, sys, bisect, collections
elf = sys.argv[1]
SOUND = "--unsound" not in sys.argv  # default: sound (burn-3, D1662 review)
syms = {}
for l in subprocess.run(["nm", "-n", elf], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    if len(p) == 3 and p[1] in "tTwW": syms.setdefault(int(p[0], 16), p[2])
starts = sorted(syms); names = {v: k for k, v in syms.items()}
def func_at(a):
    i = bisect.bisect_right(starts, a) - 1
    return syms[starts[i]] if i >= 0 else None
dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", elf], capture_output=True, text=True).stdout
edges = collections.defaultdict(set); cur = None; adrp = {}
HDR = re.compile(r"^[0-9a-f]+ <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
for line in dis.splitlines():
    m = HDR.match(line)
    if m: cur = m.group(1); adrp = {}; continue
    m = INS.match(line)
    if not m or cur is None: continue
    op, args = m.group(2), m.group(3)
    t = re.search(r"<([^>+]+)>", args)
    if op in ("bl", "b") or op.startswith(("b.", "cb", "tb")):
        if t: edges[cur].add(t.group(1))
    elif op == "adr" and t:
        a = int(args.split(",")[1].strip().split()[0], 16)
        if a in syms: edges[cur].add(syms[a])
    elif op == "adrp":
        r, v = [x.strip() for x in args.split(",")[:2]]; adrp[r] = int(v.split()[0], 16)
    elif op == "add" and "#" in args:
        p = [x.strip() for x in args.split(",")]
        if len(p) >= 3 and p[1] in adrp:
            try: a = adrp[p[1]] + int(p[2].lstrip("#").split()[0], 0)
            except ValueError: continue
            if a in syms: edges[cur].add(syms[a])
# data pointers: R_AARCH64_RELATIVE addends; attribute to the section they live in (init/preinit arrays are roots)
sec = {}
for l in subprocess.run(["readelf", "-SW", elf], capture_output=True, text=True).stdout.splitlines():
    m = re.match(r"\s*\[\s*\d+\]\s+(\S+)\s+\S+\s+([0-9a-f]+)\s+[0-9a-f]+\s+([0-9a-f]+)", l)
    if m: sec[m.group(1)] = (int(m.group(2), 16), int(m.group(3), 16))
roots = {"_start"}; datarefs = collections.defaultdict(set)
for l in subprocess.run(["readelf", "-rW", elf], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    if len(p) >= 4 and "RELATIVE" in p[2]:
        off, add = int(p[0], 16), int(p[-1], 16)
        if add in syms:
            for s in (".preinit_array", ".init_array"):
                if s in sec and sec[s][0] <= off < sec[s][0] + sec[s][1]: roots.add(syms[add])
            datarefs[syms[add]].add(off)
            if SOUND: roots.add(syms[add])  # every function whose address sits in data is a root (vtables, std::function managers, tables)
seen = set(); st = [r for r in roots]
while st:
    f = st.pop()
    if f in seen: continue
    seen.add(f); st += [g for g in edges.get(f, ()) if g not in seen]
LOOP = re.compile(r"^(lean_uv_|uv_|uv__|_ZN4lean(?:\d+)event_loop_|_ZN4lean7lthreadC|_ZN4lean12task_manager|lean_io_wait|lean_io_as_task|lean_task_spawn|lean_io_promise|lean_io_bind_task|lean_io_map_task|lean_task_pure|lean_promise_new|lean_io_get_task_state)")
reached = sorted(f for f in seen if LOOP.match(f))
allloop = sorted(f for f in names if LOOP.match(f))
print(f"# {elf.split('/')[-1]}: {len(syms)} functions, {'sound' if SOUND else 'UNSOUND'}, {len(roots)} roots, {len(seen)} reached by direct calls + code address-taking")
print(f"# loop-dependent APIs linked: {len(allloop)}; reached: {len(reached)}")
for f in reached:
    # one witness path
    par = {}; q = collections.deque(sorted(roots)); vis = set(roots)
    while q:
        x = q.popleft()
        if x == f: break
        for g in edges.get(x, ()):
            if g not in vis: vis.add(g); par[g] = x; q.append(g)
    path = [f]
    while path[-1] in par: path.append(par[path[-1]])
    print("REACHED", f, " <- ".join(path[1:6]))
print("# loop-dependent APIs whose address sits in data (relocs):", sorted(f for f in allloop if f in datarefs)[:40])
open(elf.split('/')[-1] + ".loopapis.txt", "w").write("\n".join(allloop) + "\n")
open(elf.split("/")[-1] + ".reached.txt", "w").write("\n".join(sorted(seen)) + "\n")
