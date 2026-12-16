#!/usr/bin/env python3
"""Reproduce the pinned GB10 signer link and check its ELF artifact."""
import argparse
from collections import Counter
from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import shlex
import struct
import subprocess
import tempfile

from signer_v1_preinit_build_check import inspect_v1


ENV = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "SOURCE_DATE_EPOCH": "0"}
RELATIVE = 1027
IRELATIVE = 1032
L7_UNSUPPORTED_TAGS = {2, 17, 18, 19, 23, 35, 36, 37}


def require(condition, description):
    if not condition:
        raise ValueError(description)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(arguments, cwd=None):
    return subprocess.check_output(arguments, cwd=cwd, env=ENV, text=True)


@dataclass(frozen=True)
class Segment:
    kind: int
    flags: int
    offset: int
    address: int
    filesz: int
    memsz: int
    align: int


class Elf:
    def __init__(self, path, nm):
        self.path = path
        self.data = path.read_bytes()
        require(self.data[:7] == b"\x7fELF\x02\x01\x01", f"{path}: expected ELF64 LE")
        self.kind, machine = struct.unpack_from("<HH", self.data, 16)
        require(machine == 183, f"{path}: expected AArch64")
        phoff = struct.unpack_from("<Q", self.data, 32)[0]
        width, count = struct.unpack_from("<HH", self.data, 54)
        require(width == 56 and phoff + width * count <= len(self.data), f"{path}: bad PHDR")
        self.segments = []
        for i in range(count):
            kind, flags, offset, address, _, filesz, memsz, align = struct.unpack_from(
                "<IIQQQQQQ", self.data, phoff + width * i
            )
            self.segments.append(Segment(kind, flags, offset, address, filesz, memsz, align))
        self.loads = [segment for segment in self.segments if segment.kind == 1]
        for segment in self.loads:
            require(
                segment.filesz <= segment.memsz
                and segment.offset + segment.filesz <= len(self.data)
                and segment.address + segment.memsz <= 2**64
                and segment.align > 0
                and segment.align & (segment.align - 1) == 0
                and (segment.address - segment.offset) % segment.align == 0,
                f"{path}: invalid PT_LOAD at {segment.address:#x}",
            )
        self.symbols = {}
        for line in run([nm, "-nS", "--defined-only", path]).splitlines():
            fields = line.split()
            if len(fields) == 4:
                address, size, _, name = fields
                self.symbols[name] = (int(address, 16), int(size, 16))
            elif len(fields) == 3:
                address, _, name = fields
                self.symbols[name] = (int(address, 16), 0)

    def bytes_at(self, address, count, executable=False):
        candidates = [
            segment.offset + address - segment.address
            for segment in self.loads
            if (not executable or segment.flags & 1)
            and segment.address <= address
            and address + count <= segment.address + segment.filesz
        ]
        require(len(candidates) == 1, f"{self.path}: ambiguous/unmapped file range at {address:#x}")
        offset = candidates[0]
        return self.data[offset : offset + count]

    def code(self, symbol):
        address, length = self.symbols[symbol]
        require(length > 0, f"{self.path}: missing extent for {symbol}")
        return self.bytes_at(address, length, executable=True)

    def dynamic(self):
        segments = [s for s in self.segments if s.kind == 2]
        require(len(segments) == 1, f"{self.path}: expected one PT_DYNAMIC")
        segment = segments[0]
        require(segment.filesz % 16 == 0, f"{self.path}: misaligned dynamic table")
        dynamic = self.bytes_at(segment.address, segment.filesz)
        tags = {}
        for tag, value in struct.iter_unpack("<QQ", dynamic):
            if tag == 0:
                return tags
            require(tag != 1, f"{self.path}: unexpected DT_NEEDED")
            require(tag not in tags, f"{self.path}: duplicate dynamic tag {tag}")
            tags[tag] = value
        raise ValueError(f"{self.path}: unterminated PT_DYNAMIC")

    def relocations(self, tags):
        require(tags[9] == 24 and tags[8] % 24 == 0, f"{self.path}: invalid RELA shape")
        table = self.bytes_at(tags[7], tags[8])
        records = sorted(struct.iter_unpack("<QQQ", table))
        for target, info, _ in records:
            require(info in (RELATIVE, IRELATIVE), f"{self.path}: unexpected r_info {info:#x}")
            require(any(s.address <= target and target + 8 <= s.address + s.memsz for s in self.loads),
                    f"{self.path}: unmapped relocation target {target:#x}")
        require(all(a[0] + 8 <= b[0] for a, b in zip(records, records[1:])),
                f"{self.path}: overlapping relocation targets")
        return records

    def direct_calls(self, caller, callee):
        start, _ = self.symbols[caller]
        callee_address, _ = self.symbols[callee]
        result = []
        for i, (word,) in enumerate(struct.iter_unpack("<I", self.code(caller))):
            if word >> 26 == 0b100101:
                imm = word & 0x03FFFFFF
                displacement = (imm - ((imm & 0x02000000) << 1)) * 4
                if start + 4 * i + displacement == callee_address:
                    result.append(start + 4 * i)
        return result


def inspect(path, nm, wrappers, expected):
    elf = Elf(path, nm)
    require(elf.kind == 3, f"{path}: expected ET_DYN")
    require([s.flags for s in elf.loads] == [4, 5, 6, 6], f"{path}: unexpected PT_LOAD flags")
    kinds = {s.kind for s in elf.segments}
    require(7 in kinds and 0x6474E552 in kinds, f"{path}: missing PT_TLS/PT_GNU_RELRO")
    require(3 not in kinds and 0x6474E553 not in kinds, f"{path}: unexpected interpreter/property")
    tags = elf.dynamic()
    require(not any(tags.get(tag, 0) for tag in L7_UNSUPPORTED_TAGS),
            f"{path}: unexpected L7-incompatible dynamic tag")
    records = elf.relocations(tags)
    counts = Counter(info for _, info, _ in records)
    require(len(records) == expected["relocations"], f"{path}: relocation count drift")
    resolvers = sorted(addend for _, info, addend in records if info == IRELATIVE)
    resolver_addresses = sorted(elf.symbols[symbol][0] for symbol in expected["ifunc_resolvers"])
    require(resolvers == resolver_addresses, f"{path}: IRELATIVE resolver drift")

    for name, original in wrappers.items():
        require(elf.code(f"__wrap_{name}") == original, f"{path}: {name} implementation drift")
    for name, body_hash in expected.get("scalar_wrappers", {}).items():
        symbol = f"__wrap_{name}"
        alias = f"__wrap___{name}"
        require(digest(elf.code(symbol)) == body_hash, f"{path}: {name} body drift")
        require(elf.symbols[alias] == elf.symbols[symbol], f"{path}: {name} alias drift")
    for caller, sites in expected["memcpy_call_sites"].items():
        require(elf.direct_calls(caller, "__wrap_memcpy") == sites, f"{path}: {caller} direct BL drift")

    actual = digest(elf.data)
    require(actual == expected["sha256"], f"{path}: ELF digest drift: {actual}")
    return {"sha256": actual, "relative": counts[RELATIVE], "irelative": counts[IRELATIVE],
            "size": len(elf.data)}


def relative_branch_target(pc, word, lo, width):
    immediate = (word >> lo) & ((1 << width) - 1)
    sign = 1 << (width - 1)
    return pc + 4 * ((immediate ^ sign) - sign)


def member_wrapper_flow(elf, wrapper, mask_calls, signer_call):
    start, size = elf.symbols[wrapper]
    words = {start + 4 * i: word
             for i, (word,) in enumerate(struct.iter_unpack("<I", elf.code(wrapper)))}
    require("failed" in elf.symbols, "member failure path lacks its exit helper")
    nonreturning = {elf.symbols["failed"][0]}
    if "__stack_chk_fail" in elf.symbols:
        nonreturning.add(elf.symbols["__stack_chk_fail"][0])

    edges = {}
    returns = []
    for pc, word in words.items():
        after = pc + 4
        if word == 0xd65f03c0:
            returns.append(pc)
            edges[pc] = ()
        elif word >> 26 == 0b100101:
            callee = relative_branch_target(pc, word, 0, 26)
            require(callee not in words, f"member wrapper unexpectedly calls within itself at {pc:#x}")
            edges[pc] = () if callee in nonreturning else (after,)
        elif word >> 26 == 0b000101:
            target = relative_branch_target(pc, word, 0, 26)
            edges[pc] = () if target in nonreturning else (target,)
        elif word & 0xff000010 == 0x54000000 or word & 0x7e000000 == 0x34000000:
            edges[pc] = (after, relative_branch_target(pc, word, 5, 19))
        elif word & 0x7e000000 == 0x36000000:
            edges[pc] = (after, relative_branch_target(pc, word, 5, 14))
        else:
            require(word & 0xfe000000 != 0xd6000000 and word & 0xff000000 != 0xd4000000,
                    f"unsupported member wrapper control transfer at {pc:#x}")
            edges[pc] = (after,)
        require(all(start <= target < start + size and target in words for target in edges[pc]),
                f"member wrapper control edge leaves its symbol at {pc:#x}")

    def reach(entry, stop=None):
        seen = set()
        pending = [entry]
        while pending:
            pc = pending.pop()
            if pc == stop or pc in seen:
                continue
            seen.add(pc)
            pending.extend(edges[pc])
        return seen

    install, restore = mask_calls
    checks = []
    for call in mask_calls:
        copy = words[call + 4]
        check = call + 8
        require(copy & 0xffffffe0 == 0xaa0003e0 and words[check] & 0xff00001f == 0xb5000000,
                f"expected MOV from X0 and CBNZ X0 after mask call at {call:#x}")
        checks.append(check)
    install_check, restore_check = checks
    reached = reach(start)
    require(all(pc in reached for pc in (install, install_check, signer_call, restore, restore_check)),
            "member wrapper lacks a reachable mask/sign/restore route")
    return_set = set(returns)
    require(returns and return_set <= reached and return_set <= reach(signer_call),
            "member wrapper lacks a reachable normal signer return")
    require(all(signer_call not in reach(start, cut) for cut in (install, install_check)),
            "signer can bypass the initial mask install or its check")
    require(all(not return_set & reach(start, cut) for cut in (signer_call, restore, restore_check)),
            "normal wrapper return can bypass signing, restoration or its check")
    install_failure = reach(edges[install_check][1])
    restore_failure = reach(edges[restore_check][1])
    require(not ({signer_call, *returns} & install_failure), "failed mask installation can reach signing or return")
    require(not (return_set & restore_failure), "failed mask restoration can return normally")
    return returns


def inspect_member_fixture(path, nm, wrappers, expected):
    elf = Elf(path, nm)
    require(elf.kind == 3 and 3 not in {s.kind for s in elf.segments},
            "member fixture must be static PIE")
    for name, original in wrappers.items():
        require(elf.code(f"__wrap_{name}") == original, f"member fixture: {name} body drift")
    for name, sha256 in expected["scalar_wrappers"].items():
        require(digest(elf.code(f"__wrap_{name}")) == sha256,
                f"member fixture: {name} body drift")
    counts = Counter(info for _, info, _ in elf.relocations(elf.dynamic()))
    wrapper = "__wrap_secp256k1_ecdsa_sign"
    signer = "secp256k1_ecdsa_sign"
    calls = elf.direct_calls(wrapper, signer)
    require(len(calls) == 1 and len(elf.direct_calls("main", wrapper)) == 1,
            "member fixture must wrap the fixture's only signing call")
    mask_helper = "member_sigmask"
    mask_helper_pc, _ = elf.symbols[mask_helper]
    mask_syscalls = [mask_helper_pc + 4 * index
                     for index, (word,) in enumerate(struct.iter_unpack("<I", elf.code(mask_helper)))
                     if word == 0xd4000001]
    require(len(mask_syscalls) == 1, "the mask helper must issue exactly one SVC #0")
    mask_calls = elf.direct_calls(wrapper, mask_helper)
    require(len(mask_calls) == 2 and mask_calls[0] < calls[0] < mask_calls[1],
            "the sole signer call must be between mask installation and restoration")
    wrapper_entry = elf.symbols[wrapper][0]
    # Normal external calls resume at their linked continuations. The
    # verifier treats the fixture's named failure helpers as terminal.
    return_sites = member_wrapper_flow(elf, wrapper, mask_calls, calls[0])
    return {
        "mode": "relinked-fixture",
        "reference_sha256": expected["sha256"],
        "sha256": digest(elf.data),
        "size": len(elf.data),
        "relative": counts[RELATIVE],
        "irelative": counts[IRELATIVE],
        "signer_entry": elf.symbols[signer][0],
        "wrapper_entry": wrapper_entry,
        "mask_helper_entry": mask_helper_pc,
        "mask_syscall_site": mask_syscalls[0],
        "mask_install_call": mask_calls[0],
        "mask_restore_call": mask_calls[1],
        "mask_return_words": {
            hex(pc + 4): [hex(word) for (word,) in struct.iter_unpack(
                "<I", elf.bytes_at(pc + 4, 12, executable=True))]
            for pc in mask_calls
        },
        "wrapper_ret_sites": return_sites,
        "wrapper_call": calls[0],
        "wrapper_first_return": calls[0] + 4,
        "memmove_entry": elf.symbols["__wrap_memmove"][0],
    }


def read_dependencies(path, stage):
    first_rule = path.read_text().split("\n\n", 1)[0]
    return {
        (stage / filename).resolve()
        for filename in shlex.split(first_rule.replace("\\\n", " "))[1:]
    }


ALLOCATOR_TARGETS = {
    "malloc": "mi_malloc",
    "free": "mi_free",
    "calloc": "mi_calloc",
    "realloc": "mi_realloc",
    "aligned_alloc": "mi_aligned_alloc",
    "memalign": "mi_memalign",
    "posix_memalign": "mi_posix_memalign",
    "valloc": "mi_valloc",
    "pvalloc": "mi_pvalloc",
    "malloc_usable_size": "mi_usable_size",
}


def reject_erratum_patches(elf):
    # The linker's Cortex-A53 erratum 843419 fix redirects loads through veneers named
    # __CortexA53843419_<address>; the target cores have no A53, so none may remain.
    patched = sorted(name for name in elf.symbols if name.startswith("__CortexA53843419_"))
    require(not patched, "Cortex-A53 erratum 843419 patches remain: " + ", ".join(patched))


def inspect_allocator_override(elf):
    # Elf.symbols comes from nm --defined-only, including local symbols.
    forbidden = {"_int_malloc", "_int_free", "ptmalloc_init", "main_arena",
                 "__libc_malloc", "__libc_free", "__libc_calloc", "__libc_realloc",
                 "__libc_memalign"}
    retained = sorted(name for name in elf.symbols
                      if name.split(".", 1)[0] in forbidden or "tcache" in name)
    require(not retained, "ptmalloc symbols remain: " + ", ".join(retained))
    reject_erratum_patches(elf)
    entries = {}
    for public, target in ALLOCATOR_TARGETS.items():
        pc, size = elf.symbols[public]
        target_pc, _ = elf.symbols[target]
        require(size == 4, f"{public}: expected one branch word")
        word, = struct.unpack("<I", elf.code(public))
        require(word >> 26 == 0b000101 and relative_branch_target(pc, word, 0, 26) == target_pc,
                f"{public}: expected a direct B to {target}")
        entries[public] = {"entry": pc, "word": word, "target": target, "target_entry": target_pc}
    return entries


def build(args):
    lock = json.loads(args.lock.read_text())
    roots = {
        "n0": args.n0.resolve(),
        "lean": args.toolchain.resolve(),
        "repo": args.repo.resolve(),
        "system": Path("/"),
    }
    inputs = dict(lock["inputs"])
    expected = lock["expected"]
    if args.scalar:
        inputs["scalar_source"] = lock["scalar"]["input"]
        expected = lock["scalar"]["expected"]
    member_source = getattr(args, "member_wrapper", None)
    allocator_source = None
    if args.lean_allocator:
        require(member_source is not None, "the allocator override is for the v1 member link")
        allocator_source = Path(__file__).with_name("malloc-override.S").resolve(strict=True)
    if member_source is not None:
        require(args.scalar, "a member fixture uses the scalar signer inputs")
        require(not args.smoke, "use signer_member_run.py for a relinked fixture")
        member_source = member_source.resolve(strict=True)
    paths = {}
    locked_link_inputs = set()
    for key, item in inputs.items():
        path = (roots[item["root"]] / item["path"]).resolve(strict=True)
        require(file_digest(path) == item["sha256"], f"pinned input changed: {key} ({path})")
        paths[key] = path
        if item.get("link_input"):
            locked_link_inputs.add(path)
    require(run([paths["gcc"], "-dumpmachine"]).strip() == "aarch64-linux-gnu",
            "expected native AArch64 GCC")

    wrappers = {}
    for name, source in lock["wrappers"].items():
        elf = Elf(paths[source["input"]], paths["nm"])
        original = elf.code(source["symbol"])
        require(digest(original) == source["sha256"], f"pinned routine changed: {name}")
        wrappers[name] = original

    output = args.output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="signer-static-pie-", dir=output.parent) as stage_dir:
        stage = Path(stage_dir)
        for name, original in wrappers.items():
            (stage / f"{name}.bin").write_bytes(original)
        wrapper_object = stage / "certified-strings.o"
        run([paths["gcc"], "-fPIC", "-c", Path(__file__).with_name("certified-strings.S").resolve(),
             "-o", wrapper_object.name], cwd=stage)

        objects = [wrapper_object]
        wrapped = list(wrappers)
        if "scalar_source" in paths:
            scalar = stage / "scalar.o"
            run([paths["gcc"], "-fPIC", "-c", paths["scalar_source"], "-o", scalar.name], cwd=stage)
            objects.append(scalar)
            for name in expected["scalar_wrappers"]:
                wrapped.extend((name, "__" + name))
        if member_source is not None:
            member = stage / "member-wrapper.o"
            run([paths["gcc"], "-O2", "-fPIC", "-fno-optimize-sibling-calls",
                 "-Wall", "-Wextra", "-Werror", "-c", member_source, "-o", member.name], cwd=stage)
            objects.append(member)
            wrapped.extend(("secp256k1_ecdsa_sign", "pthread_create", "initialize_libuv"))
        if allocator_source is not None:
            allocator = stage / "malloc-override.o"
            run([paths["gcc"], "-fPIC", "-c", allocator_source, "-o", allocator.name], cwd=stage)
            objects.append(allocator)
        wrapper_flags = ",".join(f"--wrap={name}" for name in wrapped)
        archives = [paths[key] for key in lock["archive_order"]]
        erratum = ["-mno-fix-cortex-a53-843419"] if args.no_cortex_a53_843419 else []
        argv = [paths["gcc"], "-static-pie", "-fuse-ld=lld", *erratum, f"-B{roots['lean'] / 'bin'}/",
             "-Wl,--no-relax,--gc-sections,--dependency-file=dependencies.d," + wrapper_flags,
             "-o", "signer.elf", paths["driver"], *(obj.name for obj in objects),
             "-Wl,--start-group", *archives, "-Wl,--end-group", "-pthread", "-lm", "-ldl", "-lrt"]
        sidecar = output.with_suffix(".link.json")
        receipt = {
            "cwd": "fresh stage with the wrapper assembly and C object files",
            "argv": [str(argument) for argument in argv],
            "environment": ENV,
            "inputs_sha256": {key: file_digest(path) for key, path in paths.items()},
            "staged_objects_sha256": {obj.name: file_digest(obj) for obj in objects},
            "b903_sha256": lock["n0_input_reference_elf_sha256"],
        }
        if allocator_source is not None:
            receipt["malloc_override_source_sha256"] = file_digest(allocator_source)
        run(argv, cwd=stage)

        actual_inputs = read_dependencies(stage / "dependencies.d", stage)
        expected_inputs = locked_link_inputs | set(objects)
        require(actual_inputs == expected_inputs,
                "link dependency drift: " + ", ".join(map(str, sorted(actual_inputs ^ expected_inputs))))
        artifact = stage / "signer.elf"
        if member_source is None:
            result = inspect(artifact, paths["nm"], wrappers, expected)
        else:
            elf = Elf(artifact, paths["nm"])
            result = inspect_v1(elf, wrappers, expected, digest, require)
            result["wrapper_source_sha256"] = file_digest(member_source)
            if allocator_source is not None:
                result["allocator_forwarders"] = inspect_allocator_override(elf)
                memset = "__memset_generic"
                aux_sites = elf.direct_calls("_dl_aux_init", memset)
                require(len(aux_sites) == 1, "expected one startup generic memset call")
                result["startup_generic_memset"] = {
                    "caller": "_dl_aux_init", "calls": aux_sites,
                    "entry": elf.symbols[memset][0], "sha256": digest(elf.code(memset)),
                }
        if args.smoke:
            observed = run([artifact])
            require(observed == "ok=1 first=52\n", f"unexpected signer smoke output: {observed!r}")
        os.replace(artifact, output)
        sidecar.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(result, sort_keys=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--n0", type=Path, required=True, help="directory containing N0 O2 archive/driver")
    parser.add_argument("--toolchain", type=Path, required=True)
    parser.add_argument("--lock", type=Path, default=Path(__file__).with_name("gb10-lock.json"))
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--scalar", action="store_true", help="link the scalar strlen and memchr routes")
    parser.add_argument("--member-wrapper", type=Path,
                        help="link a separately fingerprinted in-process capture fixture")
    parser.add_argument("--lean-allocator", action="store_true",
                        help="bind the C allocation family to the existing Lean mimalloc")
    parser.add_argument("--no-cortex-a53-843419", action="store_true",
                        help="do not let the driver request the linker's Cortex-A53 843419 load patches")
    parser.add_argument("--smoke", action="store_true")
    parser_args = parser.parse_args()
    try:
        build(parser_args)
    except (OSError, KeyError, ValueError, struct.error, subprocess.CalledProcessError) as error:
        parser.exit(1, f"error: {error}\n")


if __name__ == "__main__":
    main()
