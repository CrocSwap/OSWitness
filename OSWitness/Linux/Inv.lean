/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State
/-!
# The Linux invariant `O.inv` (D1602; lane B6)

`LinuxInv k` is what the Linux contract keeps on every reachable kernel state. The spine laws
`InvLaunch`, `InvEvent`, `InvGhost` and `InvResidency` say that launch establishes it and every step
keeps it. `FootprintsDisjoint` and `KernelRegionsVvar` are then needed only on states where it holds.

Its one field (D2656 C4, Doug D2659 option 1) is `nodup`: the thread ids are distinct. The laws are in
InvLaws.lean.
- NOT `VvarMapped` (sve-c, 2026-12-15): Linux lets the program munmap, mremap or MAP_FIXED-replace the
  `[vvar]` mapping. Its VMA is not sealed here: `CONFIG_MSEAL_SYSTEM_MAPPINGS` is unset, so
  `VM_SEALED_SYSMAP = VM_NONE` (lib/vdso/datastore.c:103). Exact rows therefore cannot keep it.
- `KernelRegionsVvar` comes instead from the Linux `provided.kernelRegions k`, taken from `k` itself
  (the read-only vvar- and kernel-written-backed bytes, wherever they are mapped). It holds at every
  `k`, with no invariant (Vdso/VdsoFacts, sve-c, main 2695f86; `linuxOS_kernelRegionsVvar` in OS.lean).

TODO(B6): the `FootprintsDisjoint` part, once B5's thread footprints are settled; the four Inv laws,
once the Linux `OSContract` is assembled.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The Linux invariant on reachable kernel states (see the module docstring). -/
structure LinuxInv (k : LinuxK) : Prop where
  /-- The thread ids are distinct: launch has one thread, and only `CLONE_THREAD` adds one, with
  an id not yet listed (Clone.lean). -/
  nodup : k.threads.Nodup

end OSWitness.Linux
end
