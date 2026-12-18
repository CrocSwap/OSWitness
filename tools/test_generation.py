"""Exercise generator failures in an isolated directory, without editing build inputs."""
from copy import deepcopy
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate
import host_profile as host


def reject(name, fn, *args):
    try:
        fn(*args)
    except ValueError:
        print("PASS", name)
        return
    raise RuntimeError("accepted " + name)


def main():
    profile = host.checked(host.capture())
    for key in ("midrs", "view", "ids"):
        changed = deepcopy(profile)
        changed[key][0] ^= 1
        reject("drift " + key, host.checked, changed)
    zero = [0] * len(host.REGISTERS)
    line = lambda cpu, a: " ".join(map(str, zero + [cpu, a, 0, 0]))
    reject("empty", host.uniform, 0, [])
    reject("incomplete", host.uniform, 2, [line(0, 0)])
    reject("reordered", host.uniform, 2, [line(1, 0), line(0, 0)])
    reject("heterogeneous EL0", host.uniform, 2, [line(0, 1), line(1, 0)])
    reject("short register row", host.uniform, 1, ["0"])
    kernel = generate.kernel_text
    data = kernel.capture()
    reject("kernel byte drift", kernel.module, bytes([data[0] ^ 1]) + data[1:])
    reject("truncated", kernel.module, data[:-1])
    reject("missing windows", kernel.windows, [0] * 2048)
    files = generate.outputs()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "out"
        generate.generate(root, False)
        generate.verify(root, files)
        for rel, data in files.items():
            p = root / rel
            p.write_bytes(data + b"!")
            reject("modified " + rel, generate.verify, root, files)
            p.unlink()
            reject("missing " + rel, generate.verify, root, files)
            p.symlink_to(root / "absent")
            reject("linked " + rel, generate.verify, root, files)
            p.unlink()
            p.write_bytes(data)
            p.chmod(0o755)
            reject("mode " + rel, generate.verify, root, files)
            p.chmod(0o644)
        extra = root / "extra"
        extra.touch()
        reject("extra", generate.verify, root, files)
        extra.unlink()
        alias = root.parent / "alias"
        alias.symlink_to(root.parent)
        for existing in (True, False):
            reject("linked ancestor", generate.generate, alias / ("out" if existing else "new"), existing)
        generate.generate(root, True)


if __name__ == "__main__":
    main()
