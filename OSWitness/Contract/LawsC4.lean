/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.Laws
/-!
# C4 laws (Doug D2167): silent-event confinement (Faults N1) and kernel-provided code

Definitions only. A new bundle beside `OSContract.Laws` (which is unchanged): `OSContract.LawsC4`.
The Linux instance is `Linux/LawsC4Facts`. How each OS hypothesis of IsaWitness's multi-threaded
run theorems (Lane CO, C1-C3) maps to OSWitness is `docs/C4-OBLIGATION-MAP.md`.

* Faults, N1 (re-freeze). `SilentConfined`: a silent event (interrupt, preemption, migration)
  changes user-visible content only in the interrupted thread's rseq kernel fields, or by zeroing
  lazy-free bytes. One silent event may rewrite several rseq fields (up to 24 bytes), and the
  hardware does not make that one single-copy-atomic store. A peer that accesses those bytes
  adjacent to the event makes a `Drafts.Race`: the event is part of a `Deploy.KernelStep`
  (`env = false`), it is not a sync access, and `EnvExempt` exempts only environment steps. So a
  race-free run never shows a peer the multi-word write, and the run model's atomicity is sound
  for exactly the runs the DRF-SC premise covers. Every other kernel store a peer can observe is a
  declared call write or a named environment step (`Deploy.EnvAtomicStep`, one aligned word:
  `OneWord`).
* VdsoCode (C5, TODO at `Family/Provided`). `VdsoMapped`: at every resume, the bytes at
  `vdsoBase k` are `vdsoImage`, executable, in a `.vdso`-backed region that is not user-writable.
  It is NOT an OS law and NOT in the bundle: Linux lets a program munmap, mremap or
  MAP_FIXED-replace `[vdso]` (`Linux/Inv`; DESIGN "[vdso] stays where exec put it"). It is the
  shape of a deployment obligation, discharged at the deployment layer (D2167 piece P3).
* Not stated (burn-5 H1(ii), boss flag 20261217T061446): no futex wait/wake ordering law. No
  C1-C3 consumer needs the `WAKE -> woken thread` edge: a mutex gets its ordering from the atomic
  on the lock word, and the run model is an SC interleaving. A guard that `SwitchFrom` skips
  waiting threads would restrict the model's behaviours (more trust) for no consumer.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract)

/-! ## Faults: N1 confinement of silent events -/

/-- A silent event of `tid` changes user-visible content only in `tid`'s rseq kernel fields (up to
top-byte aliases, `InBuffersT`: under TBI a store is seen at every alias, D2475), or by zeroing a
lazy-free byte. -/
def OSContract.SilentConfined : Prop :=
  ∀ u k tid u' k', O.faults.silent u k tid u' k' → ∀ va,
    O.space.content k' u' va ≠ O.space.content k u va →
      (∃ r, O.threads.rseq k tid = some r ∧ InBuffersT r.kernelFields va) ∨
      (O.space.lazyFree k va ∧ O.space.content k' u' va = some 0#8)

/-! ## VdsoCode: the shape of the deployment obligation (not an OS law) -/

/-- At every resume, the pinned vDSO image is mapped at `vdsoBase k`: each byte is executable, in a
`.vdso`-backed region that is not user-writable, and its content is the image byte. -/
def OSContract.VdsoMapped : Prop :=
  ∀ s k tid, O.resumeInv s k tid → ∀ (i : Nat) (h : i < O.provided.vdsoImage.length),
    let va := O.provided.vdsoBase k + BitVec.ofNat 64 i
    O.space.execAllowed k va ∧
    (∃ r, O.space.region k va = some r ∧ r.backing = .vdso ∧ r.perms.write = false) ∧
    O.space.content k (userSide s) va = some (O.provided.vdsoImage[i]'h)

/-! ## The bundle -/

/-- The C4 OS laws. -/
structure OSContract.LawsC4 : Prop where
  silentConfined : O.SilentConfined

end OSWitness.Contract
end
