/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
/-!
# `mremap(old, oldLen, newLen, flags, new)` (arm64 nr 216)

mm/mremap.c:1965. Flags `MREMAP_MAYMOVE` 1, `MREMAP_FIXED` 2, `MREMAP_DONTUNMAP` 4
(include/uapi/linux/mman.h:9-11). On success the call returns a page-aligned address `a`. Without
`MAYMOVE` that is `old` without its top byte, because Linux takes the tag off the old address first
(:1984) and returns it so (:1530, :1563, :1576). Under `FIXED` it is `new`;
with a tag in `new` the call fails (:1977-1978, :1787). The first `min` pages move: the page at `a + j` carries the region and the content
the page at `old + j` had. A grown tail takes the permissions of the old mapping, and an anonymous
tail reads as zero. Pages of the old range outside the new one leave the record, except under
`DONTUNMAP`, where they stay recorded. Private anonymous ones then read as zero; for other pages the row leaves the content
open (a private mapping of a file shows the file again, measured on GB10). Nothing outside the two ranges changes.

Gaps in the old range: the first page must be recorded (EFAULT, :1662-1663). A call that grows, or that has `DONTUNMAP`
without `FIXED`, needs every page (:1722-1741), and `FIXED` with a smaller length needs every page that moves. All other
calls ask no more (:1679-1681) and succeed over gaps (:1561-1563, :1826-1860; measured on GB10). At a gap nothing moves:
what was at the new address before stays there. A gap is a page that isn't mapped: the record must hold every mapping of
the old range. A special mapping counts as cut only where Linux has to cut it.

Free pages below the stack (`stackReserve`) are recorded, but for Linux they are gaps (measured on GB10). In the old range
they don't move and stay reserve, as in `munmap`. A page that arrives in the reserve is no reserve any more, as in `mmap`.
Don't use the row for a call on pages of the program's own stack: the record can still count pages as reserve that the
stack has grown into, and Linux moves those (measured on GB10).

Without `MREMAP_FIXED` Linux takes only a free place (`get_unmapped_area`; in place `vma_expandable`): no page of the new
range outside the old one was mapped before.

An old length of 0 gives a second mapping of the same shared memory, and the old pages stay. Linux rounds a length above
`2^64 - 4096` to 0 (`PAGE_ALIGN` in 64 bits), so it counts as 0 here, too (measured on GB10).

The row says that an error changes nothing. That is not always true in Linux:
with `MREMAP_FIXED` a failed call can already have removed the pages at the destination
(mm/mremap.c:1372-1384), or moved the first of several mappings (measured on GB10). Don't use the
row for a failed call with `MREMAP_FIXED`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrMremap : Nat := 216

/-- mm/mremap.c: EAGAIN (:1744 mlock limit), EFAULT (:1663, :1725, :1741 old range not one
mapping), EINTR (:1929 killable lock), EINVAL (alignment, flags, overlap :1764-1804), ENOMEM
(no room, map count :1747, :1821), EPERM (sealed, :1667). -/
def mremapErrnos : List Nat := [EAGAIN, EFAULT, EINTR, EINVAL, ENOMEM, EPERM]

/-- The old mapping may grow or be kept by `MREMAP_DONTUNMAP`: not a special mapping
(`__install_special_mapping` sets `VM_DONTEXPAND`, mm/mmap.c:1465: the vDSO and `[vvar]`, which is
also `VM_PFNMAP`) and not kernel-written. Otherwise growing is EFAULT (mm/mremap.c:1740-1741) and
`MREMAP_DONTUNMAP` is EINVAL (:1700-1702). sve-c, from the B3 vvar work. -/
def mremapMayExpand (b : Backing) : Prop := b ≠ .vdso ∧ b ≠ .vvar ∧ ∀ n, b ≠ .kernelWritten n

def mremapRow : CallRow LinuxK Nat := fun i r =>
  let old := i.args 0
  let po := pageRound (i.args 1).toNat % 2 ^ 64
  let pn := pageRound (i.args 2).toNat
  let flags := i.args 3
  let new := i.args 4
  let mayMove := flags.getLsbD 0
  let fixed := flags.getLsbD 1
  let dontUnmap := flags.getLsbD 2
  let oldRng : Buffer := ⟨old, po⟩
  let mapped : VA → Prop := fun va => i.k.regions va ≠ none ∧ ¬ i.k.stackReserve va
  ∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = e.mapEdits ∧
    match e.ret with
    | .ok a =>
        let newRng : Buffer := ⟨a, pn⟩
        a.toNat % pageSize = 0 ∧ old.toNat % pageSize = 0 ∧ 0 < pn ∧
        (mayMove = false → a.toNat = old.toNat % 2 ^ 56) ∧ (fixed = true → a = new) ∧
        e.mapEdits = [oldRng, newRng] ∧
        ((0 < po → ∀ va, (⟨old, pageSize⟩ : Buffer).ContainsT va → mapped va) ∧
          (po < pn ∨ (dontUnmap = true ∧ fixed = false) → ∀ va, oldRng.ContainsT va → mapped va) ∧
          (fixed = true → pn < po → ∀ va, (⟨old, pn⟩ : Buffer).ContainsT va → mapped va)) ∧
        (po < pn ∨ dontUnmap = true → ∀ va r, oldRng.ContainsT va → i.k.regions va = some r →
          mremapMayExpand r.backing) ∧
        (po < pn ∨ fixed = true ∨ dontUnmap = true → 0 < po →
          ¬ specialSplitAt i.k old ∧ ¬ specialSplitAt i.k (old + BitVec.ofNat 64 po)) ∧
        (pn < po → ¬ specialSplitAt i.k (old + BitVec.ofNat 64 pn) ∧
          ¬ specialSplitAt i.k (old + BitVec.ofNat 64 po)) ∧
        (fixed = false → ∀ va, newRng.ContainsT va → ¬ oldRng.ContainsT va →
          i.k.regions va = none ∨ i.k.stackReserve va) ∧
        ∃ rg st sr, e.k' = { i.k with regions := rg, stored := st, stackReserve := sr } ∧
          (∀ va, ¬ oldRng.ContainsT va → ¬ newRng.ContainsT va →
            rg va = i.k.regions va ∧ st va = i.k.stored va ∧ (sr va ↔ i.k.stackReserve va)) ∧
          (∀ j, j < po → j < pn → ∀ va, TagAlias (a + BitVec.ofNat 64 j) va →
            (mapped (old + BitVec.ofNat 64 j) →
              rg va = i.k.regions (old + BitVec.ofNat 64 j) ∧ ¬ sr va ∧
              space.content e.k' u' va = space.content i.k i.user (old + BitVec.ofNat 64 j)) ∧
            (¬ mapped (old + BitVec.ofNat 64 j) →
              rg va = i.k.regions va ∧ (sr va ↔ i.k.stackReserve va) ∧
              space.content e.k' u' va = space.content i.k i.user va)) ∧
          (∀ j, po ≤ j → j < pn → ∀ va, TagAlias (a + BitVec.ofNat 64 j) va →
            ¬ sr va ∧ ∃ r0 b, i.k.regions old = some r0 ∧ rg va = some ⟨r0.perms, b⟩ ∧
            (r0.backing = .anon → b = .anon ∧ space.content e.k' u' va = some 0#8)) ∧
          (∀ va, oldRng.ContainsT va → ¬ newRng.ContainsT va →
            (sr va ↔ i.k.stackReserve va) ∧
            (dontUnmap = true → rg va = i.k.regions va ∧
              (∀ r, i.k.regions va = some r → r.backing = .anon → ¬ i.k.stackReserve va →
                space.content e.k' u' va = some 0#8) ∧
              (¬ mapped va → space.content e.k' u' va = space.content i.k i.user va)) ∧
            (dontUnmap = false →
              (¬ i.k.stackReserve va → rg va = none ∧ st va = none ∧ u'.map va = none) ∧
              (i.k.stackReserve va → rg va = i.k.regions va ∧ st va = i.k.stored va)))
    | .err errno => errno ∈ mremapErrnos ∧ e.mapEdits = [] ∧ e.k' = i.k

end OSWitness.Linux
end
