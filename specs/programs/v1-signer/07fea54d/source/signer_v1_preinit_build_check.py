"""Structural checks for the independently linked v1 wrapper review artifact."""

from collections import Counter
import struct


from signer_v1_filter import policy

EXPECTED_FILTER = b"".join(struct.pack("<HBBI", *row) for row in policy())


def inspect_v1(elf, wrappers, expected, digest, require):
    require(elf.kind == 3 and all(segment.kind != 3 for segment in elf.segments),
            "v1 candidate is not a static PIE")
    tags = elf.dynamic()
    relocs = elf.relocations(tags)
    counts = Counter(info for _, info, _ in relocs)
    require(counts[1032] == 0 and counts[1027] == len(relocs), "expected only relative relocations")
    for name, original in wrappers.items():
        require(elf.code(f"__wrap_{name}") == original, f"v1 candidate {name} implementation drift")
    for name, sha256 in expected["scalar_wrappers"].items():
        require(digest(elf.code(f"__wrap_{name}")) == sha256, f"v1 candidate scalar {name} changed")

    names = (
        "prepare_process", "_dl_relocate_static_pie", "initialize_standalone",
        "_ZL17mi_process_attachv", "init_have_lse_atomics", "mi_option_set", "mi_version",
        "__wrap_secp256k1_ecdsa_sign", "secp256k1_ecdsa_sign", "v1_full_mask",
        "v1_touch_stack", "v1_seal", "v1_filter", "v1_finish", "v1_full_mask_svc", "__wrap_pthread_create",
        "pthread_create", "v1_worker", "__pthread_create_2_1", "main", "_start",
    )
    symbols = {name: elf.symbols[name][0] for name in names}
    require(elf.bytes_at(symbols["v1_full_mask_svc"], 4, executable=True) == struct.pack("<I", 0xd4000001),
            "the linked worker mask anchor must be SVC #0")
    preinit = tags[32]
    require(tags[33] == 8 and (preinit, 1027, symbols["prepare_process"]) in relocs,
            "expected exactly one relative preinit entry to prepare_process")
    filter_va, filter_size = elf.symbols["v1_filter"]
    require(filter_size == len(EXPECTED_FILTER) and
            elf.bytes_at(filter_va, filter_size) == EXPECTED_FILTER, "v1 seccomp filter differs")
    require(elf.code("mi_version") == struct.pack("<II", 0x528ed8a0, 0xd65f03c0),
            "linked mimalloc version differs")
    wrapper = "__wrap_secp256k1_ecdsa_sign"
    signer = "secp256k1_ecdsa_sign"
    warm_and_sign = elf.direct_calls(wrapper, signer)
    require(len(warm_and_sign) == 2, "expected a separate warm and selected signer visit")
    scrub = scrub_after_signing(elf, require)
    iou = preinit_disables_io_uring(elf, require)
    sealmask = seal_reblocks_signals(elf, require)
    warm, selected = warm_and_sign
    sites = {
        "driver": elf.direct_calls("main", wrapper),
        "warm": [warm],
        "selected": [selected],
        "touch": elf.direct_calls(wrapper, "v1_touch_stack"),
        "seal": elf.direct_calls(wrapper, "v1_seal"),
        "handoff": elf.direct_calls(wrapper, "v1_finish"),
        "preinit_mask": elf.direct_calls("prepare_process", "v1_full_mask"),
        "options": elf.direct_calls("prepare_process", "mi_option_set"),
        "worker_mask": elf.direct_calls("v1_worker", "v1_full_mask"),
        "pthread_start": elf.direct_calls("__wrap_pthread_create", "__pthread_create_2_1"),
    }
    require(all(len(sites[key]) == 1 for key in
                ("driver", "touch", "seal", "handoff", "preinit_mask", "worker_mask", "pthread_start")),
            "expected one linked call at each named wrapper stage")
    require(len(sites["options"]) == 2 and sites["preinit_mask"][0] < sites["options"][0],
            "missing preinit option order")
    require(warm < sites["touch"][0] < sites["seal"][0] < selected < sites["handoff"][0],
            "unexpected warm, touch, seal and selected call order")
    lean_thread = "_ZN4lean7lthread3impC2ERKNSt3__18functionIFvvEEE"
    libuv_launch = elf.direct_calls(lean_thread, "__wrap_pthread_create")
    require(len(libuv_launch) == 1, "the Lean libuv lthread must reach the linked pthread trampoline")
    return {
        "mode": "v1-preinit-review-candidate",
        "register_scrub": scrub,
        "preinit_io_uring": iou,
        "seal_mask": sealmask,
        "reference_sha256": expected["sha256"],
        "sha256": digest(elf.data),
        "relative": counts[1027],
        "irelative": counts[1032],
        "size": len(elf.data),
        "symbols": symbols,
        "calls": sites,
        "lean_lthread_trampoline": libuv_launch,
        "preinit_slot": preinit,
        "selected_return": selected + 4,
    }


SCRUB_WORDS = [0xaa1f03e1, 0xaa1f03e2, 0xaa1f03e3, 0xaa1f03e4, 0xaa1f03e5, 0xaa1f03e6, 0xaa1f03e7, 0xaa1f03e8, 0xaa1f03e9, 0xaa1f03ea, 0xaa1f03eb, 0xaa1f03ec, 0xaa1f03ed, 0xaa1f03ee, 0xaa1f03ef, 0xaa1f03f0, 0xaa1f03f1, 0xaa1f03f2, 0xd51b421f, 0x4f00e400, 0x4f00e401, 0x4f00e402, 0x4f00e403, 0x4f00e404, 0x4f00e405, 0x4f00e406, 0x4f00e407, 0x4f00e408, 0x4f00e409, 0x4f00e40a, 0x4f00e40b, 0x4f00e40c, 0x4f00e40d, 0x4f00e40e, 0x4f00e40f, 0x4f00e410, 0x4f00e411, 0x4f00e412, 0x4f00e413, 0x4f00e414, 0x4f00e415, 0x4f00e416, 0x4f00e417, 0x4f00e418, 0x4f00e419, 0x4f00e41a, 0x4f00e41b, 0x4f00e41c, 0x4f00e41d, 0x4f00e41e, 0x4f00e41f, 0xd51b443f]


def scrub_after_signing(elf, require):
    """CT2.R0-R4: the register scrub starts within two words after each signer call."""
    import struct as _struct
    wrapper = "__wrap_secp256k1_ecdsa_sign"
    entry, size = elf.symbols[wrapper]
    body = elf.code(wrapper)
    words = list(_struct.unpack("<%dI" % (len(body) // 4), body))
    calls = elf.direct_calls(wrapper, "secp256k1_ecdsa_sign")
    require(len(calls) == 2, "expected the warm and the selected signing call")
    n = len(SCRUB_WORDS)
    starts = [i for i in range(len(words) - n + 1) if words[i:i + n] == SCRUB_WORDS]
    require(len(starts) == 2, "expected exactly two register scrubs in the wrapper")
    for call in calls:
        index = (call - entry) // 4
        require(any(index < start <= index + 3 for start in starts),
                f"no register scrub right after the signing call at {call:#x}")
    return {"calls": calls, "scrubs": [entry + 4 * start for start in starts], "words": n}


def preinit_disables_io_uring(elf, require):
    """prepare_process sets UV_USE_IO_URING before any other call it makes."""
    setenv = elf.direct_calls("prepare_process", "setenv")
    require(len(setenv) == 1, "expected one setenv call in prepare_process")
    others = [site for name in ("v1_full_mask", "mi_option_set")
              for site in elf.direct_calls("prepare_process", name)]
    require(bool(others) and setenv[0] < min(others), "setenv must precede every other preinit call")
    return {"setenv": setenv, "first_other": min(others)}


def seal_reblocks_signals(elf, require):
    """v1_seal calls v1_full_mask before every SVC it executes (mlockall, prctl, seccomp)."""
    import struct as _struct
    entry, size = elf.symbols["v1_seal"]
    words = _struct.unpack("<%dI" % (size // 4), elf.code("v1_seal"))
    svcs = [entry + 4 * i for i, w in enumerate(words) if w == 0xd4000001]
    masks = elf.direct_calls("v1_seal", "v1_full_mask")
    require(len(masks) == 1, "expected one v1_full_mask call in v1_seal")
    require(len(svcs) >= 3 and masks[0] < min(svcs), "v1_full_mask must precede every SVC in v1_seal")
    return {"mask_call": masks[0], "first_svc": min(svcs), "svcs": len(svcs)}
