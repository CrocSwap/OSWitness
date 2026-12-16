import re, subprocess, sys, collections
R = "/home/doug/fleet/sprint/rta-libuv/"
lost = set(open(R + "lost.txt").read().split())
reach2 = set(open(R + "signer-1657-p2.elf.reached.txt").read().split())
def nmaddr(p):
    d = collections.defaultdict(set); a = {}
    for l in subprocess.run(["nm", p], capture_output=True, text=True).stdout.splitlines():
        q = l.split()
        if len(q) == 3: d[q[0]].add(q[2]); a[q[2]] = q[0]
    return d, a
by1, a1 = nmaddr(R + "signer-872a.elf"); by2, a2 = nmaddr(R + "signer-1657-p2.elf")
link1, link2 = set(a1), set(a2)
reach1 = set(open(R + "signer-872a.elf.reached.txt").read().split())
reach2 = {n for x in reach2 if x in a2 for n in by2[a2[x]]}
reach1 = {n for x in reach1 if x in a1 for n in by1[a1[x]]}
lost = reach1 - reach2
obs2 = set("brk clock_gettime close execve exit_group futex getrandom gettid madvise mlockall mmap mprotect munmap openat prctl prlimit64 read readlinkat rseq rt_sigaction rt_sigprocmask seccomp set_robust_list set_tid_address sigaltstack sysinfo write".split())
THREAD = re.compile(r"(pthread_create|create_thread|lthread|start_thread|v1_worker|initialize_libuv|uv_|uv__|event_loop|_mi_theap_init|mi_thread_init|mi_os_numa_node_get|_mi_prim_numa_node_count)")
rows = open("docs/syscall-census.tsv").read().splitlines()
out = [rows[0]]; cnt = collections.Counter(); det = []
for r in rows[1:]:
    c = r.split("\t")
    if len(c) < 8 or "signer-872a.elf" not in c[5]: out.append(r); continue
    syms = [t for t in re.findall(r"[A-Za-z_][\w.$]*(?:::[\w.$~]+)*", c[5].split(":", 1)[1]) if t in link1 or "::" in t]
    site = syms[0] if syms else None
    name, ev = c[0], c[4]; new = ev; why = ""
    if "strace" in ev:
        if name in obs2 and (not THREAD.search(c[5]) or name == "futex"): pass
        else:
            new = "static-reached" if (site and site in reach2) or not site else ("static-linked" if site in link2 else "absent")
            why = "observed in 872a only on the libuv/event-loop thread path; not observed in 07fea54d (N=10)"
            if new == "static-reached" and THREAD.search(c[5]): why += "; still statically reachable only via the Lean task-manager lthread path, which runs only for Task objects and none is created"
    elif ev.startswith("static") and site and site in lost and all((t in lost) or (t not in link2) for t in syms):
        new = "static-linked" if site in link2 else "absent"
        why = f"{site} is reached in 872a only through initialize_libuv; unreached in 07fea54d"
    if new != ev: cnt[f"{ev}->{new}"] += 1; det.append(f"{name}\t{ev}->{new}\t{site}\t{c[5][16:110]}")
    else: cnt["kept"] += 1
    c[5] = c[5].replace("signer-872a.elf", "signer-07fea54d.elf")
    c[4] = new
    if why: c[7] = (c[7] + "; " if c[7] else "") + f"D1662 ({ev} in 872a): {why}"
    out.append("\t".join(c))
print(dict(cnt)); print("\n".join(det))
open(sys.argv[1], "w").write("\n".join(out) + "\n")
