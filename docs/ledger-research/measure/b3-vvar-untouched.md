# b3-vvar-untouched: the signer never munmaps, mremaps or MAP_FIXED-maps [vvar]/[vdso] (GB10)

Binary: ~/fleet/sprint/burn-4-scratch/modelat-capture-782b/signer-872a.elf (sha256 872a9eb9…3d3e, the
Deploy/V1 pin). Launched as the census does: argv[0] only, empty environment (`env -i`), stdin
`/dev/null`, cwd `/`. Under `gdb -batch -x b3-vvar-untouched.gdb` (ASLR off under gdb, so the ranges
are stable), every mmap/munmap/mremap entry and exit is caught, its arguments are printed, and the
mappings are dumped at the first stop.

Result (b3-vvar-untouched.out; each call is printed twice, at entry and at exit):
- [vvar] 0xfffff7ffa000-0xfffff7ffe000 r--p, [vdso] 0xfffff7ffe000-0xfffff8000000 r-xp.
- 7 munmap, 0 mremap, 11 mmap, 0 of them MAP_FIXED.
- No munmap/mremap/MAP_FIXED range overlaps [vvar] or [vdso].

With the census (munmap only from mimalloc's mi_os_prim_free on its own allocations; mremap has
no direct call path from the roots; no MAP_FIXED in the signer), this is the evidence for the
DESIGN §7 program condition: the signer never moves or removes [vvar]/[vdso] (timeOK and vdsoBase
are fixed to the exec-time vvar; sve-c finding, ledger provided/vvarWordStep).
