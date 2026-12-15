/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.VdsoFacts
/-!
# The Linux invariant `O.inv` (D1602; lane B6)

`LinuxInv vvar k` is what the Linux contract keeps on every reachable kernel state. The spine laws
`InvLaunch`, `InvEvent`, `InvGhost` and `InvResidency` say launch establishes it and every step keeps
it. `FootprintsDisjoint` and `KernelRegionsVvar` are then needed only on states where it holds.

Fields so far:
- `vvarMapped`: the vvar pages are mapped read-only at `vvar`, and no other region is kernel-updated
  (`VvarMapped`, Vdso.lean). It gives `KernelRegionsVvar` (burn-3 F-B3-1).
  The per-step preservation lemmas are sve-c's, in `Linux/InvVvar.lean` (boss, 2026-12-15).

TODO(B6): add the `FootprintsDisjoint` part once B5's thread footprints are settled; prove the four
Inv laws when the Linux `OSContract` is assembled.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The Linux invariant on reachable kernel states, for a process whose vvar pages are at `vvar`. -/
structure LinuxInv (vvar : VA) (k : LinuxK) : Prop where
  vvarMapped : VvarMapped vvar k

/-- `KernelRegionsVvar` for a Linux contract whose `inv` implies `LinuxInv`. -/
theorem kernelRegionsVvar_of_linuxInv {O : OSContract} {vvar : VA} (hK : O.K = LinuxK)
    (hs : HEq O.space space) (hp : HEq O.provided (provided vvar))
    (hinv : ∀ k : O.K, O.inv k → LinuxInv vvar (cast hK k)) : O.KernelRegionsVvar :=
  kernelRegionsVvar hK hs hp fun k h => (hinv k h).vvarMapped

end OSWitness.Linux
end
