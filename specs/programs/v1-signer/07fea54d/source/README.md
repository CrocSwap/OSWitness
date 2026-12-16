# v1 signer 07fea54d (D1662): source recipe

The registered recipe for the v1 signer. It is the 872a recipe with `initialize_libuv` wrapped to a no-op, so the
Lean runtime starts no event-loop thread and the signer is single-threaded (D1650, D1657, D1662).

On the pinned AArch64 Linux toolchain (GB10), run from the repository root:

```sh
specs/programs/v1-signer/07fea54d/source/reproduce.sh [output.elf]
```

The script checks every snapshot and support hash, then builds the Lean library and C driver in a temporary directory.
It links `relink.elf` and checks that its SHA-256 is `07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf`.
Toolchain: Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. `gb10-lock.json` pins the compiler, linker,
runtime archives and repository inputs by SHA-256. The three repository inputs are committed at their original paths
under `specs/programs/` (`heap-v2/heap-v2.elf`, `memmove/memory.elf`,
`signer-bytearray/static-pie/scalar-strings.S`), so `--repo` is this repository's root.

## Difference from the 872a recipe

The 872a recipe is the snapshot from the archived CertiFFI repository, `specs/programs/v1-signer/872a/source`.
It reproduces `872a9eb9…3d3e` byte for byte (`docs/ledger-research/measure/m13/build-base.log`).
The 07fea54d recipe differs in exactly three files (`../RECIPE-DIFF-*.diff`):

1. `wrapper-p2.c` = 872a's `signer_v1_preinit_wrapper.c` with 4 lines appended:
   `void __wrap_initialize_libuv(void) {}`.
   - The file keeps the name it was built under, `wrapper-p2.c`. The name is embedded in the ELF as an `STT_FILE`
     symbol, so renaming it changes the digest.
2. `signer_static_pie.py`: `initialize_libuv` is added to the `--wrap` list (one line).
3. `reproduce.sh`:
   - the expected digest is 07fea54d;
   - the temporary directory's name changes;
   - the `cmp` against a committed `../signer.elf` is dropped: the ELF is not committed, and the digest check stands
     in its place.

`LINK-SUPPORT-SHA256SUMS` is updated for files 1 and 2. Everything else, the `src/` snapshot (39 files,
`SOURCE-SHA256SUMS`) included, is byte-identical to the 872a recipe.

Reproduced twice, byte for byte (`docs/ledger-research/measure/m14-repin.md`).

The original 872a README follows.

---
# Source snapshot for the 872a signer

On the pinned AArch64 Linux toolchain, run this from the repository root.

```sh
specs/programs/v1-signer/872a/source/reproduce.sh
```

The script checks all snapshot and support hashes, builds the Lean library and C driver in a temporary directory, links `relink.elf`, and verifies that it matches the registered binary byte for byte. The default output is `relink.elf` in the working directory. Pass a new output path as the sole argument to place it elsewhere. The build uses Lean 4.35.0 at commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. `gb10-lock.json` pins the native compiler, linker, runtime archives, and repository link inputs by SHA-256.

The expected ELF digest is `872a9eb97405f71839b60d9a3b239fc0da5781fde2816ed390f3442c463b3d3e`. `SOURCE-SHA256SUMS` is relative to `src/` and pins its 39 files. `872a.link.json` preserves the original link command, environment and digests. `ARCHIVE-MEMBERS.txt` records the original archive order so locale changes cannot affect the archive digest. The library archive built from the snapshot has SHA-256 `55c87ae021fbc8229277f1598a8e3b4972b241fb79d1fdb453a6888d0ceff7ce`. The native driver has SHA-256 `442d54b35a8a6c2a42d2474becd8d9c48dc5bfba2e835dc4ec3a3e56822d229f`.

The snapshot and exact link inputs supply source provenance for the binary first registered on main at `8fb05ac2b`. They were recovered from the original source and link work directories. The binary was built with the checked-in preinit wrapper and the pinned prebuilt toolchain.
