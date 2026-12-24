#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for SSB-MITIGATED/linux.py. FAKE roots for each kernel mode and thread state, both ways,
with a synthetic ELF64 image (mkelf) and a synthetic [vdso] (fake proc/self/maps + mem) for the
(c) MSR-SSBS scan; every fake plant also asserts the
NODE line of the sysfs control (a NODE regression is caught: runtime-arch MED-1). Where the real
kernel is in prctl mode (GB10), REAL probes on --root / with a clean image: a child that never
opts in FAILs ('thread vulnerable'); PR_SPEC_DISABLE alone FAILs ('thread mitigated' is
reversible) and PASSes under --assume NO-PRCTL-POSTSEAL; DISABLE then ENABLE FAILs ('thread
vulnerable'); PR_SPEC_FORCE_DISABLE PASSes and a second thread inherits it. Prints
'PLANT <name> <expected> <rc> VERDICT <v>'; a plant whose reason line is missing prints
'VERDICT NONE'."""
import ctypes, os, shutil, signal, struct, subprocess, sys, tempfile, threading, time

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
VUL = "sys/devices/system/cpu/vulnerabilities/spec_store_bypass"
PRCTL = "Mitigation: Speculative Store Bypass disabled via prctl\n"
FORCE = "Mitigation: Speculative Store Bypass disabled\n"
CPU = {"proc/cpuinfo": "processor\t: 0\nFeatures\t: fp asimd sb\n",
       "sys/devices/system/cpu/cpu0/regs/identification/midr_el1": "synthetic\n"}
PID = 4242
NOP, RET = 0xD503201F, 0xD65F03C0
MSR_IMM0, MSR_IMM1, MSR_X17, MRS_X3 = 0xD503403F, 0xD503413F, 0xD51B42D1, 0xD53B42C3


def mkelf(path, segs, cut=(0, 0), skew=0):
    """A minimal ELF64 LE AArch64 file; segs = [(flags, [words])] (flags 5 = R+X, 4 = R), each on
    its own page. cut = bytes that the program header leaves out at the start and end of a segment
    (they stay in the file, so in the mapped page); skew moves vaddr against the file offset."""
    n = len(segs)
    body, ph = bytes(4096 - 64 - 56 * n), b""
    for i, (fl, words) in enumerate(segs):
        data = b"".join(struct.pack("<I", w) for w in words)
        o, sz = 4096 * (i + 1) + cut[0], len(data) - sum(cut)
        va = 0x400000 + 0x10000 * i + o + skew
        ph += struct.pack("<IIQQQQQQ", 1, fl, o, va, va, sz, sz, 0x10000)
        body += data.ljust(4096, b"\0")
    hdr = (b"\x7fELF" + bytes([2, 1, 1]) + bytes(9) +
           struct.pack("<HHIQQQIHHHHHH", 2, 183, 1, 0x400000, 64, 0, 0, 64, 56, n, 0, 0, 0))
    open(path, "wb").write(hdr + ph + body)
    return path


def vdso(words):
    """A fake proc/self/maps + proc/self/mem with an ELF [vdso] of `words` at 0x2000."""
    t = tempfile.mkdtemp(prefix="rta-ssb-vdso-")
    mkelf(os.path.join(t, "v"), [(5, words)])
    elf = open(os.path.join(t, "v"), "rb").read()
    shutil.rmtree(t)
    end = 0x2000 + (len(elf) + 0xFFF & ~0xFFF)
    return {"proc/self/maps": f"00002000-{end:08x} r-xp 00000000 00:00 0      [vdso]\n",
            "proc/self/mem": (b"\0" * 0x2000 + elf).ljust(end, b"\0")}


VDSO = vdso([NOP, RET])


def thr(tid, v):
    return {f"proc/{PID}/task/{tid}/status": f"Name:\tprocess\nSpeculation_Store_Bypass:\t{v}\n"}


def write(d, files):
    for rel, t in files.items():
        os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
        open(os.path.join(d, rel), "wb" if isinstance(t, bytes) else "w").write(t)


def run(root, phase, st, pids, image, assume, more=()):
    args = sum((["--pid", str(p)] for p in pids), [])
    args += ["--image", image] if image else []
    args += sum((["--image", m] for m in more), [])
    args += ["--assume", assume] if assume else []
    return subprocess.run([sys.executable, "-I", CHECK, "--root", root, "--phase", phase, "--state",
                           st, *args], capture_output=True, text=True, timeout=60)


def report(name, expect, r, need=None):
    v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
    for n in ([need] if isinstance(need, str) else need or []):
        if n not in r.stdout:
            v = [f"VERDICT NONE (missing: {n})"]
    print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
    if os.environ.get("PLANT_VERBOSE"):
        print(r.stdout + r.stderr)


def plant(name, expect, files, pids=(), during=None, pre_only=False, image=[(5, [NOP, RET])],
          assume=None, need=()):
    d = tempfile.mkdtemp(prefix="rta-ssb-")
    try:
        write(d, {**CPU, **VDSO, **files})
        img = None
        if image is not None:
            img = os.path.join(d, "image")
            if isinstance(image, bytes):
                open(img, "wb").write(image)
            else:
                mkelf(img, image)
        st = os.path.join(d, "st.json")
        r = run(d, "pre", st, pids, img, assume)
        if not pre_only:
            write(d, during or {})
            r = run(d, "exit", st, pids, img, assume)
        report(name, expect, r, ([f"NODE /{VUL}"] if VUL in files else []) + list(need))
    finally:
        shutil.rmtree(d)


F = dict
plant("prctl-force-mitigated-threads", "PASS", F({VUL: PRCTL}, **thr(4242, "thread force mitigated"),
      **thr(4243, "thread force mitigated")), pids=(PID,), need=(f"NODE /proc/{PID}/task/4243/status",))
plant("prctl-thread-mitigated-reversible", "FAIL", F({VUL: PRCTL}, **thr(4242, "thread mitigated")),
      pids=(PID,), pre_only=True)
plant("prctl-thread-mitigated-assumed", "PASS", F({VUL: PRCTL}, **thr(4242, "thread mitigated")),
      pids=(PID,), assume="NO-PRCTL-POSTSEAL", need=("ASSUMED NO-PRCTL-POSTSEAL",))
plant("prctl-one-thread-vulnerable", "FAIL", F({VUL: PRCTL}, **thr(4242, "thread force mitigated"),
      **thr(4243, "thread vulnerable")), pids=(PID,), pre_only=True)
plant("unmitigated-thread-vulnerable", "FAIL", F({VUL: PRCTL}, **thr(4242, "thread vulnerable")),
      pids=(PID,), pre_only=True)
plant("prctl-mode-no-pid", "FAIL", {VUL: PRCTL}, pre_only=True)
plant("prctl-pid-without-threads", "FAIL", {VUL: PRCTL, f"proc/{PID}/cmdline": "x"}, pids=(PID,),
      pre_only=True)
plant("prctl-status-line-missing", "FAIL", F({VUL: PRCTL}, **{f"proc/{PID}/task/4242/status":
      "Name:\tprocess\n"}), pids=(PID,), pre_only=True)
plant("prctl-unknown", "FAIL", F({VUL: PRCTL}, **thr(4242, "unknown")), pids=(PID,), pre_only=True)
plant("force-on-no-pid", "PASS", {VUL: FORCE})
plant("force-on-globally-mitigated-thread", "PASS", F({VUL: FORCE}, **thr(4242, "globally mitigated")),
      pids=(PID,))
plant("not-affected-no-image-needed", "PASS", {VUL: "Not affected\n"}, image=None)
plant("vulnerable-kernel", "FAIL", {VUL: "Vulnerable\n"}, pre_only=True)
plant("force-on-dropped-during-run", "FAIL", {VUL: FORCE}, during={VUL: PRCTL})
plant("sysfs-missing", "FAIL", {}, pre_only=True)
plant("ssbs-hwcap-absent-is-info-only", "PASS", {VUL: FORCE, "proc/cpuinfo": "Features\t: fp\n"})
plant("image-missing-arg", "FAIL", {VUL: FORCE}, image=None, pre_only=True, need=("(c) needs --image",))
plant("image-msr-ssbs-imm0", "FAIL", {VUL: FORCE}, image=[(5, [NOP, MSR_IMM0, RET])], pre_only=True,
      need=("MSR SSBS, #imm 0xd503403f",))
plant("image-msr-ssbs-imm1", "FAIL", {VUL: FORCE}, image=[(5, [MSR_IMM1, RET])], pre_only=True)
plant("image-msr-ssbs-reg", "FAIL", {VUL: FORCE}, image=[(5, [NOP, NOP, MSR_X17])], pre_only=True,
      need=("MSR SSBS, Xt 0xd51b42d1",))
plant("image-mrs-ssbs-read-ok", "PASS", {VUL: FORCE}, image=[(5, [MRS_X3, RET])])
plant("image-msr-in-data-segment-ok", "PASS", {VUL: FORCE}, image=[(5, [NOP, RET]), (4, [MSR_IMM1])])
plant("image-second-exec-segment", "FAIL", {VUL: FORCE}, image=[(5, [NOP, RET]), (5, [MSR_X17])],
      pre_only=True)
plant("image-no-exec-segment", "FAIL", {VUL: FORCE}, image=[(4, [NOP])], pre_only=True)
for name, words, cut, skew, need in (
        ("just-after-segment", [NOP, RET, MSR_IMM1, RET], (0, 8), 0, "MSR SSBS, #imm 0xd503413f"),
        ("just-before-segment", [MSR_IMM1, RET, NOP, RET], (8, 0), 0, "MSR SSBS, #imm 0xd503413f"),
        ("segment-start-2-bytes-off", [NOP, MSR_IMM1, RET], (2, 0), 0, "MSR SSBS, #imm 0xd503413f"),
        ("segment-not-page-congruent", [NOP, RET], (0, 0), 4, "is not mapped page to page")):
    with tempfile.TemporaryDirectory() as tmp:
        elf = open(mkelf(os.path.join(tmp, "e"), [(5, words)], cut, skew), "rb").read()
    plant(f"image-msr-{name}" if not skew else f"image-{name}", "FAIL", {VUL: FORCE}, image=elf,
          pre_only=True, need=(need,))
plant("vdso-msr-ssbs-reg", "FAIL", {VUL: FORCE, **vdso([NOP, MSR_X17, RET])}, pre_only=True,
      need=("[vdso]", "MSR SSBS, Xt 0xd51b42d1"))
plant("vdso-msr-ssbs-imm", "FAIL", {VUL: FORCE, **vdso([MSR_IMM0, RET])}, pre_only=True)
plant("vdso-missing", "FAIL", {VUL: FORCE, "proc/self/maps": "00400000-00401000 r-xp 0 0:0 0 x\n"},
      pre_only=True, need=("[vdso] mappings in proc/self/maps: 0",))
plant("vdso-clean-mrs-ok", "PASS", {VUL: FORCE, **vdso([MRS_X3, RET])}, need=("NODE /proc/self/mem",))
plant("image-not-elf", "FAIL", {VUL: FORCE}, image=b"#!/bin/sh\n", pre_only=True,
      need=("not a 64-bit little-endian ELF",))


def real(name, expect, ctl, need, extra_thread=False, assume=None):
    """A real child on --root /: runs the prctl sequence `ctl` (PR_SPEC_* values), optionally starts
    a second thread, then waits; the check runs on its pid with a clean synthetic image."""
    rd, wr = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(rd)
        libc = ctypes.CDLL(None, use_errno=True)
        for v in ctl:
            libc.prctl(53, 0, v, 0, 0)     # PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, v
        if extra_thread:
            threading.Thread(target=time.sleep, args=(30,), daemon=True).start()
        os.write(wr, b"r")
        time.sleep(30)
        os._exit(0)
    os.close(wr)
    os.read(rd, 1)
    d = tempfile.mkdtemp(prefix="rta-ssb-real-")
    try:
        img = os.path.join(d, "image")
        mkelf(img, [(5, [NOP, RET])])
        report(name, expect, run("/", "pre", os.path.join(d, "st.json"), (pid,), img, assume), need)
    finally:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
        shutil.rmtree(d)


try:
    real_mode = open("/" + VUL).read()
except OSError:
    real_mode = ""
if real_mode == PRCTL:
    DISABLE, ENABLE, FORCE_DISABLE = 4, 2, 8
    real("real-not-opted-in", "FAIL", (), "Speculation_Store_Bypass 'thread vulnerable'")
    real("real-disable-reversible", "FAIL", (DISABLE,), "Speculation_Store_Bypass 'thread mitigated'")
    real("real-disable-assumed", "PASS", (DISABLE,), "ASSUMED NO-PRCTL-POSTSEAL", assume="NO-PRCTL-POSTSEAL")
    real("real-disable-then-enable", "FAIL", (DISABLE, ENABLE), "Speculation_Store_Bypass 'thread vulnerable'")
    real("real-force-disable", "PASS", (FORCE_DISABLE,), "'thread force mitigated'")
    real("real-force-then-enable-refused", "PASS", (FORCE_DISABLE, ENABLE), "'thread force mitigated'")
    real("real-force-second-thread", "PASS", (FORCE_DISABLE,), "2 thread(s)", extra_thread=True)


def dyn(name, expect, images, need):
    """burn-3 LOW-2: a DYNAMIC image passes only with its interpreter and every DT_NEEDED object
    also given (and scanned); real host files, fake root (force-on kernel, clean vDSO)."""
    d = tempfile.mkdtemp(prefix="rta-ssb-dyn-")
    try:
        write(d, {**CPU, **VDSO, VUL: FORCE})
        r = run(d, "pre", os.path.join(d, "st.json"), (), images[0], None, images[1:])
        report(name, expect, r, need)
    finally:
        shutil.rmtree(d)


LD, LIBC = "/lib/ld-linux-aarch64.so.1", "/lib/aarch64-linux-gnu/libc.so.6"
if all(os.path.exists(p) for p in ("/bin/true", LD, LIBC)):
    dyn("dynamic-image-alone", "FAIL", ["/bin/true"], ("not scanned: ['ld-linux-aarch64.so.1', 'libc.so.6']",))
    dyn("dynamic-image-libc-missing", "FAIL", ["/bin/true", LD], ("not scanned: ['libc.so.6']",))
    dyn("dynamic-image-with-every-object", "PASS", ["/bin/true", LD, LIBC], ("image " + LIBC,))

# Exercise a static PIE with no interpreter or shared dependencies.
with tempfile.TemporaryDirectory() as tmp:
    exe = os.path.join(tmp, "static-pie")
    subprocess.run(["/usr/bin/cc", "-x", "c", "-static-pie", "-o", exe, "-"],
                   input=b"int main(void) { return 0; }", check=True, timeout=15)
    dyn("static-pie-alone", "PASS", [exe], ("interpreter/needed objects none",))
