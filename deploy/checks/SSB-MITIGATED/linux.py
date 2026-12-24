#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""SSB-MITIGATED, Linux instance (Doug D2366). Generic meaning: from the seal on, at every step of
every thread of the deployment, speculative store bypass (SSB, Spectre v4) is mitigated: no load
speculatively bypasses an older store to the same address; and no deployment thread writes
PSTATE.SSBS (burn-3 MED-1: the /proc per-thread status is the kernel's TIF_SSBD task flag, not
PSTATE.SSBS; a user MSR persists until the kernel next re-imposes the task's choice, at context
switch or prctl). (Under the kernel route below it holds
for the whole run; the card runs post-seal, which is what CT0 needs.)

Ways a deployment can satisfy it (this entry does not choose):
  (1) PROGRAM: before the seal every thread calls prctl(PR_SET_SPECULATION_CTRL,
      PR_SPEC_STORE_BYPASS, PR_SPEC_FORCE_DISABLE) (status 'thread force mitigated': one-way; a
      later PR_SPEC_ENABLE fails EPERM, measured on GB10), kernel in prctl mode. PR_SPEC_DISABLE
      ('thread mitigated') is REVERSIBLE (a later PR_SPEC_ENABLE succeeds, measured on GB10), so it
      counts only with the named deployment condition NO-PRCTL-POSTSEAL (no prctl after the seal,
      e.g. the post-seal syscall filter denies it), passed as --assume NO-PRCTL-POSTSEAL and
      printed as an ASSUMED line, to be discharged by the citing profile;
  (2) KERNEL: the kernel mitigates every task (ssbd=force-on: sysfs 'Mitigation: Speculative
      Store Bypass disabled' without 'via prctl'), or the CPU is not affected;
  (3) a seccomp filter installed without SECCOMP_FILTER_FLAG_SPEC_ALLOW force-disables SSB on
      kernels whose arch_seccomp_spec_mitigate does so. NOT on GB10's kernel (7.0.0-1019): a thread
      that installs a filter (flags 0) stays 'thread vulnerable' (measured 2026-12-17), so (3) is
      only as good as its per-thread reading, which this check takes anyway.
(c) PROGRAM PART, every route: EL0 can set PSTATE.SSBS itself (MSR SSBS needs no privilege on
FEAT_SSBS hardware, arch/arm64/kernel/proton-pack.c; hiding the hwcap hides discovery, not the
instruction), defeating (1) and (2) until the kernel next rewrites the task's SSBS. So no
EL0-executable code of the deployment contains an MSR-to-SSBS encoding:
  * the image: --image PATH (the deployment's ELF; a profile parameter) is scanned over every
    executable PT_LOAD segment, in WHOLE PAGES as the kernel maps it (fs/binfmt_elf.c elf_map: from
    the page of its first byte to the end of the page of its last), word-aligned, for
    MSR SSBS, #imm ((w & 0xFFFFF0FF) == 0xD503403F,
    conservative: burn-3's exact mask is 0xFFFFFEFF) and MSR SSBS, Xt ((w & 0xFFFFFFE0) ==
    0xD51B42C0) (assembled with GNU as on GB10; MRS from SSBS is a read and is allowed);
  * the vDSO (reviewer-2 LOW-1: EL0 code in every process, not in the image): the kernel maps the
    same vDSO into every process, so the check scans its own [vdso] (/proc/self/maps and
    /proc/self/mem under --root) the same way.
  * dynamic images (burn-3 LOW-2): the first --image is the deployment; its PT_INTERP and every
    DT_NEEDED object (recursively, of every scanned image) must also be given as an --image
    (matched by basename / soname) and is scanned the same way; otherwise FAIL closed.
Required unless the CPU is not affected; without --image, or without a readable [vdso], FAIL.
CITATION PLAN (reviewer-2 LOW-2): a profile citing this entry discharges
NO-PRCTL-POSTSEAL from facts (prctl, 167, not in the filter allowlist, statically, as with 293),
or uses PR_SPEC_FORCE_DISABLE; not by a bare --assume.

Linux instance, at launch AND at exit:
  * kernel mode (/sys/devices/system/cpu/vulnerabilities/spec_store_bypass): 'Vulnerable' FAILs;
    unchanged between launch and exit;
  * prctl mode needs --pid (the deployment's process, at the seal: the run record), else FAIL;
    every thread (/proc/PID/task/*/status) must report 'thread force mitigated', 'globally
    mitigated' or 'not vulnerable' (arm64 reports this only when the CPU is not affected, so it is
    consistent with any mode), or 'thread mitigated' under --assume NO-PRCTL-POSTSEAL;
  * (c) the image scan above.
(b) CHIP CONFORMANCE is a premise, not checked: the mitigation works on the chip (AArch64:
FEAT_SSBS with PSTATE.SSBS = 0 honoured, or SMCCC ARCH_WORKAROUND_2); printed as INFO (MIDRs, the
ssbs hwcap). On GB10 (Cortex-X925 0xd85, Cortex-A725 0xd87) erratum 3194386 ("MSR SSBS is not
self-synchronising") makes the kernel hide the ssbs hwcap from EL0 and add a speculation barrier
after its own SSBS writes; the entry relies on that barrier for the kernel's transitions, one
more reason the program's own writes are excluded by (c).
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE [--pid PID ...]
       [--image PATH]... [--assume NO-PRCTL-POSTSEAL]
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed."""
import argparse, glob, json, os, struct, sys

PAGE = 4096    # the deployment kernel's page size; another one FAILs on the real root
OK_THREAD = ("not vulnerable", "thread force mitigated", "globally mitigated")
MSR_SSBS = ((0xFFFFF0FF, 0xD503403F, "MSR SSBS, #imm"), (0xFFFFFFE0, 0xD51B42C0, "MSR SSBS, Xt"))


def read(root, rel):
    print(f"NODE /{rel}")
    return open(os.path.join(root, rel)).read().strip()


def mode_of(s):
    """'none' (not affected), 'global' (force-on), 'prctl' (per thread), or 'vulnerable'."""
    if s == "Not affected":
        return "none"
    if s.startswith("Mitigation:") and "Speculative Store Bypass disabled" in s:
        return "prctl" if "via prctl" in s else "global"
    return "vulnerable"


def scan(b, lo, hi, base):
    """(base, offset, word, form) of every MSR-to-SSBS word in b[lo:hi]; lo is word-aligned."""
    return [(base, o, w, f) for o in range(lo, min(hi, len(b)) - 3, 4)
            for w in struct.unpack_from("<I", b, o) for m, v, f in MSR_SSBS if w & m == v]


def msr_ssbs_hits(b, path):
    """(vaddr of file offset 0, offset, word, form) of every MSR-to-SSBS word in a page that an
    executable PT_LOAD maps."""
    if b[:4] != b"\x7fELF" or b[4] != 2 or b[5] != 1:
        raise ValueError(f"{path}: not a 64-bit little-endian ELF")
    phoff, = struct.unpack_from("<Q", b, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", b, 0x36)
    hits, nx = [], 0
    for i in range(phnum):
        p_type, p_flags, p_off, p_vaddr, _, p_filesz = struct.unpack_from("<IIQQQQ", b,
                                                                           phoff + i * phentsize)
        if p_type != 1 or not p_flags & 1:
            continue
        nx += 1
        if (p_off - p_vaddr) % PAGE:
            raise ValueError(f"{path}: segment at file offset {p_off:#x} is not mapped page to "
                             "page")
        lo, hi = p_off - p_off % PAGE, p_off + p_filesz
        hits += scan(b, lo, hi + -hi % PAGE, p_vaddr - p_off)
    if nx == 0:
        raise ValueError(f"{path}: no executable PT_LOAD segment")
    return hits, nx


def dyn_deps(b, path):
    """(PT_INTERP path or None, [DT_NEEDED names]) of an ELF64 LE image."""
    phoff, = struct.unpack_from("<Q", b, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", b, 0x36)
    ph = [struct.unpack_from("<IIQQQQ", b, phoff + i * phentsize) for i in range(phnum)]
    interp = None
    for t, _, off, _, _, sz in ph:
        if t == 3:
            interp = b[off:off + sz].split(b"\0")[0].decode()
    loads = [(v, off, sz) for t, _, off, v, _, sz in ph if t == 1]

    def at(va):
        for v, off, sz in loads:
            if v <= va < v + sz:
                return off + va - v
        raise ValueError(f"{path}: dynamic address {va:#x} outside every PT_LOAD")
    needed, strtab = [], None
    for t, _, off, _, _, sz in ph:
        if t == 2:
            ents = [struct.unpack_from("<qQ", b, off + 16 * i) for i in range(sz // 16)]
            strtab = next((v for tag, v in ents if tag == 5), None)
            idx = [v for tag, v in ents if tag == 1]
            if idx and strtab is None:
                raise ValueError(f"{path}: DT_NEEDED without DT_STRTAB")
            for i in idx:
                o = at(strtab) + i
                needed.append(b[o:b.index(b"\0", o)].decode())
    return interp, needed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--phase", choices=("pre", "exit"), required=True)
    ap.add_argument("--state", required=True)
    ap.add_argument("--pid", type=int, action="append", default=[])
    ap.add_argument("--image", action="append", default=[])
    ap.add_argument("--assume", action="append", default=[], choices=("NO-PRCTL-POSTSEAL",))
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    fail = False

    def cond(ok, what):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what}")

    if root == "/":
        ps = os.sysconf("SC_PAGESIZE")
        cond(ps == PAGE, f"page size {ps} (need {PAGE}, the one the image scan uses)")
    s = read(root, "sys/devices/system/cpu/vulnerabilities/spec_store_bypass")
    m = mode_of(s)
    cond(m != "vulnerable", f"kernel SSB mode {m!r} (sysfs: {s!r}; need not 'Vulnerable')")
    ok_thread = OK_THREAD
    if "NO-PRCTL-POSTSEAL" in a.assume:
        print("ASSUMED NO-PRCTL-POSTSEAL: no thread of the deployment calls prctl after the seal, so "
              "'thread mitigated' (PR_SPEC_DISABLE, reversible) holds from the seal on")
        ok_thread += ("thread mitigated",)
    if m == "prctl":
        cond(bool(a.pid), "prctl mode: the per-thread mitigation needs --pid (the deployment's "
                          "process at the seal)" if not a.pid else
                          f"prctl mode: per-thread check of {len(a.pid)} process(es)")
    for pid in a.pid:
        tasks = sorted(glob.glob(os.path.join(root, f"proc/{pid}/task/*/status")))
        cond(bool(tasks), f"pid {pid}: {len(tasks)} thread(s) (need >= 1)")
        for t in tasks:
            print(f"NODE /{os.path.relpath(t, root)}")
            st = dict(l.split(":", 1) for l in open(t).read().splitlines() if ":" in l)
            v = st.get("Speculation_Store_Bypass", "<missing>").strip()
            cond(v in ok_thread, f"pid {pid} tid {t.split('/')[-2]}: Speculation_Store_Bypass "
                                 f"{v!r} (need one of {list(ok_thread)})")
    if m != "none":
        if not a.image:
            cond(False, "(c) needs --image PATH (the deployment's ELF): EL0 MSR SSBS would "
                        "defeat every route")
        else:
            names = {os.path.basename(p): p for p in a.image}
            for img in a.image:
                print(f"NODE {os.path.abspath(img)}")
                b = open(img, "rb").read()
                hits, nx = msr_ssbs_hits(b, img)
                cond(not hits, f"(c) image {img}: {nx} executable segment(s), MSR-to-SSBS words: "
                               + (", ".join(f"{f} {w:#010x} at {v + o:#x}" for v, o, w, f in hits[:6])
                                  or "none"))
                interp, needed = dyn_deps(b, img)
                deps = list(dict.fromkeys(([os.path.basename(interp)] if interp else []) + needed))
                miss = [n for n in deps if n not in names]
                cond(not miss, f"(c) image {img}: interpreter/needed objects {deps or 'none'}; not "
                               f"scanned: {miss or 'none'} (need every one given as an --image)")
        vd = [l.split()[0] for l in read(root, "proc/self/maps").splitlines() if l.endswith("[vdso]")]
        cond(len(vd) == 1, f"(c) [vdso] mappings in proc/self/maps: {len(vd)} (need 1)")
        if len(vd) == 1:
            lo, hi = (int(x, 16) for x in vd[0].split("-"))
            print("NODE /proc/self/mem")
            with open(os.path.join(root, "proc/self/mem"), "rb") as mem:
                mem.seek(lo)
                vb = mem.read(hi - lo)
            nx = msr_ssbs_hits(vb, "[vdso]")[1]
            hits = scan(vb, 0, len(vb), lo)      # the whole mapping is executable
            cond(not hits, f"(c) [vdso] {hi - lo} bytes: {nx} executable segment(s), MSR-to-SSBS "
                           "words: " + (", ".join(f"{f} {w:#010x}" for v, o, w, f in hits[:6])
                                        or "none"))
    midr = sorted({read(root, os.path.relpath(p, root)) for p in
                   glob.glob(os.path.join(root, "sys/devices/system/cpu/cpu*/regs/identification/"
                                                "midr_el1"))})
    feats = [l for l in read(root, "proc/cpuinfo").splitlines() if l.startswith("Features")]
    ssbs = bool(feats) and all("ssbs" in l.split() for l in feats)
    print(f"INFO (b) chip premise, not checked: MIDR {midr or 'unreadable'}; ssbs hwcap "
          f"{'present' if ssbs else 'absent (no FEAT_SSBS, or hidden: erratum 3194386)'}")
    if a.phase == "pre":
        json.dump({"mode": m}, open(a.state, "w"))
        print(f"STATE mode {m} -> {a.state}")
    else:
        before = json.load(open(a.state))["mode"]
        cond(before == m, f"kernel SSB mode launch {before!r} -> exit {m!r} (need unchanged)")
    print(f"VERDICT {'FAIL' if fail else 'PASS'}")
    sys.exit(1 if fail else 0)


if __name__ == "__main__":
    try:
        main()
    except SystemExit:
        raise
    except Exception as e:  # fail closed
        print(f"ERROR {type(e).__name__}: {e}")
        print("VERDICT FAIL")
        sys.exit(1)
