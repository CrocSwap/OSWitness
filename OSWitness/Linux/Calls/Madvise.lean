/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
/-!
# `madvise(addr, len, advice)` (arm64 nr 233)

mm/madvise.c:2034 -> :2010 `do_madvise`. The region set never changes. Success needs page-aligned `addr` and every
page of `[addr, addr + pageRound len)` recorded; errors may be any `anyErrno` and leave each byte either as it was
or with the advice applied. v1 specifies the advice values the census needs:
- `MADV_DONTNEED` (4): a private anonymous page then reads as zero, and no page in the range stays lazily free; a
  private file page reverts to the file (its content is not specified here);
- `MADV_FREE` (8): content kept; an anonymous page becomes lazily free, while non-anonymous pages may still succeed
  with `lazyFree` unconstrained;
- `MADV_NORMAL`, `RANDOM`, `SEQUENTIAL`, `WILLNEED`, `HUGEPAGE`, `NOHUGEPAGE` (0-3, 14, 15): content and lazy-free
  state kept (residency may change). Other advice keeps only the frame: changes confined to the range, regions kept.
  Guard pages (`MADV_GUARD_INSTALL`, 102) are not modelled: a later access gets `SIGSEGV`, which the fault
  classification does not allow for a page in the region set. Any unlisted advice (such as guard-page installation)
  may restart (`-ERESTARTNOINTR`, :45).
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

def nrMadvise : Nat := 233

def EHWPOISON : Nat := 133

/-- The errors of `madvise`: every number. `MADV_REMOVE` calls the file system, which chooses the number. -/
def madviseErrnos : List Nat := anyErrno

def madvDontneed : Nat := 4
def madvFree : Nat := 8

/-- Advice that keeps content and the lazy-free state (include/uapi/asm-generic/mman-common.h:45-63). -/
def madvKeeps : List Nat := [0, 1, 2, 3, 14, 15]

/-- Page `va` unchanged by the call: same owned content, same lazy-free state. -/
def SamePage (k k' : LinuxK) (u u' : UserSide) (va : VA) : Prop :=
  space.content k' u' va = space.content k u va ∧ (k'.lazyFree va ↔ k.lazyFree va)

/-- The effect of `advice` at address `va`. -/
def adviceEffect (advice : Nat) (k k' : LinuxK) (u u' : UserSide) (va : VA) : Prop :=
  if advice = madvDontneed then
    (∀ r, k.regions va = some r → r.backing = .anon → space.content k' u' va = some 0#8) ∧
      ¬ k'.lazyFree va
  else if advice = madvFree then
    space.content k' u' va = space.content k u va ∧
      ((∃ r, k.regions va = some r ∧ r.backing = .anon) → k'.lazyFree va)
  else if advice ∈ madvKeeps then SamePage k k' u u' va
  else True

/-- Not covered: `MADV_REMOVE` makes a hole in an output file, and here the output stays as it was (D4701). -/
def madviseRow : CallRow LinuxK Nat := fun i r =>
  let addr := i.args 0
  let len := (i.args 1).toNat
  let advice := ((i.args 2).setWidth 32).toNat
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
