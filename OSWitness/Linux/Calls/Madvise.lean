/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
/-!
# `madvise(addr, len, advice)` (arm64 nr 233)

mm/madvise.c:2034 -> :2010 `do_madvise`. The region set never changes. Every page of
`[addr, addr + pageRound len)` must be recorded, else ENOMEM; the kernel applies the advice to the
mapped VMAs first and reports ENOMEM at the end (:1663-1740), so an error leaves each page either
as it was or with the advice applied. v1 specifies the advice values the census needs:
- `MADV_DONTNEED` (4): a private anonymous page then reads as zero (DESIGN C1) and is no longer
  lazily free; a private file page reverts to the file (its content is not specified here);
- `MADV_FREE` (8, anonymous only, :810): content kept, the page becomes lazily free (A-F2 d);
- `MADV_NORMAL`, `RANDOM`, `SEQUENTIAL`, `WILLNEED`, `HUGEPAGE`, `NOHUGEPAGE` (0-3, 14, 15):
  content and lazy-free state kept (residency may change).
Other advice keeps only the frame: changes confined to the range, regions kept. Guard pages
(`MADV_GUARD_INSTALL`, 102) are not modelled: a later access gets `SIGSEGV`, which the fault
classification does not allow for a page in the region set. Guard-page
installation may restart (`-ERESTARTNOINTR`, :45).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrMadvise : Nat := 233

def EHWPOISON : Nat := 133

/-- The return values documented at mm/madvise.c:1997-2009, plus EINTR (killable lock, :1783),
EACCES (:1027), EFAULT and EHWPOISON (populate, :985-987), EBUSY (`MADV_COLLAPSE`, mm/khugepaged.c:2748),
EOPNOTSUPP (`MADV_REMOVE`, fs/open.c:337). -/
def madviseErrnos : List Nat :=
  [EACCES, EAGAIN, EBADF, EBUSY, EFAULT, EHWPOISON, EINTR, EINVAL, EIO, ENOMEM, EOPNOTSUPP, EPERM]

def madvDontneed : Nat := 4
def madvFree : Nat := 8

/-- Advice that keeps content and the lazy-free state (include/uapi/asm-generic/mman-common.h:45-63). -/
def madvKeeps : List Nat := [0, 1, 2, 3, 14, 15]

/-- Page `va` unchanged by the call: same owned content, same lazy-free state. -/
def SamePage (k k' : LinuxK) (u u' : UserSide) (va : VA) : Prop :=
  space.content k' u' va = space.content k u va ∧ (k'.lazyFree va ↔ k.lazyFree va)

/-- The effect of `advice` on recorded page `va`. -/
def adviceEffect (advice : Nat) (k k' : LinuxK) (u u' : UserSide) (va : VA) : Prop :=
  if advice = madvDontneed then
    (∀ r, k.regions va = some r → r.backing = .anon → space.content k' u' va = some 0#8) ∧
      ¬ k'.lazyFree va
  else if advice = madvFree then
    space.content k' u' va = space.content k u va ∧
      ((∃ r, k.regions va = some r ∧ r.backing = .anon) → k'.lazyFree va)
  else if advice ∈ madvKeeps then SamePage k k' u u' va
  else True

def madviseRow : CallRow LinuxK Nat := fun i r =>
  let addr := i.args 0
  let len := (i.args 1).toNat
  let advice := (i.args 2).toNat
  let rng : Buffer := ⟨addr, pageRound len⟩
  (∃ e u', r = .done e u' ∧ e.Framed i.user u' ∧ e.writes = [rng] ∧ e.mapEdits = [rng] ∧
    ∃ st lz, e.k' = { i.k with stored := st, lazyFree := lz } ∧
      (∀ va, ¬ rng.ContainsT va → st va = i.k.stored va ∧ (lz va ↔ i.k.lazyFree va)) ∧
      (∀ va, rng.ContainsT va → ∀ m, u'.map va = some m → ∃ r, i.k.regions va = some r ∧
        (m.perms.read → r.perms.read) ∧ (m.perms.write → r.perms.write) ∧
        (m.perms.exec → r.perms.exec)) ∧
      match e.ret with
      | .ok v => v = 0#64 ∧ addr.toNat % pageSize = 0 ∧
          ∀ va, rng.ContainsT va → i.k.regions va ≠ none ∧ adviceEffect advice i.k e.k' i.user u' va
      | .err errno => errno ∈ madviseErrnos ∧
          ∀ va, rng.ContainsT va →
            SamePage i.k e.k' i.user u' va ∨ adviceEffect advice i.k e.k' i.user u' va) ∨
  (advice ∉ madvDontneed :: madvFree :: madvKeeps ∧ ∃ u', r = .restart .restartNoIntr [] u')

end OSWitness.Linux
end
