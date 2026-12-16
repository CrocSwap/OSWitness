/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
public import OSWitness.Linux.Calls.Munmap
public import OSWitness.Linux.Calls.Mprotect
public import OSWitness.Linux.Calls.Brk
public import OSWitness.Linux.Calls.Madvise
public import OSWitness.Linux.Calls.Mremap
/-!
# C1 space rows: frame and kernel-state shape (for the linuxOS table laws)

Every completed space row (mmap, munmap, mprotect, brk, madvise, mremap) is strictly framed, and
its kernel state is the input's with only the space fields replaced (`SpaceRowEdit`: regions,
stored bytes, lazy-free set, stack reserve, break). So it keeps output (`written`, `stdoutObj`,
`stderrObj`: `RowsKeepOutput`), footprints and sync locations (`owner`, `syncSet`, `declaredBy`:
`FootprintsByCalls`), and every other field. Requested by surge-program-a (B2 table-wide lift)
and used by B5's `FootprintsByCalls`.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- `k'` is `k` with only the space fields replaced. -/
def SpaceRowEdit (k k' : LinuxK) : Prop :=
  ∃ R S L T B, k' = { k with regions := R, stored := S, lazyFree := L, stackReserve := T, brk := B }

theorem spaceRowEdit_refl (k : LinuxK) : SpaceRowEdit k k :=
  ⟨k.regions, k.stored, k.lazyFree, k.stackReserve, k.brk, rfl⟩

/-- What a space edit keeps: output, and the ghost thread state (footprints, sync locations). -/
theorem SpaceRowEdit.keeps {k k' : LinuxK} (h : SpaceRowEdit k k') :
    k'.written = k.written ∧ k'.stdoutObj = k.stdoutObj ∧ k'.stderrObj = k.stderrObj ∧
      k'.owner = k.owner ∧ k'.syncSet = k.syncSet ∧ k'.declaredBy = k.declaredBy := by
  obtain ⟨R, S, L, T, B, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}

theorem mmapRow_framed (h : mmapRow i (.done e u')) : e.Framed i.user u' := by
  obtain ⟨e', u'', hr, hf, -⟩ := h
  cases hr; exact hf

theorem mmapRow_spaceEdit (h : mmapRow i (.done e u')) : SpaceRowEdit i.k e.k' := by
  obtain ⟨e', u'', hr, -, -, hm⟩ := h
  cases hr
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok a =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, R, S, T, hk⟩ := hm
    exact ⟨R, S, i.k.lazyFree, T, i.k.brk, hk⟩
  | err n =>
    obtain ⟨-, -, hk, -⟩ := hm
    rw [hk]; exact spaceRowEdit_refl _

theorem munmapRow_framed (h : munmapRow i (.done e u')) : e.Framed i.user u' := by
  obtain ⟨e', u'', hr, hf, -⟩ := h
  cases hr; exact hf

theorem munmapRow_spaceEdit (h : munmapRow i (.done e u')) : SpaceRowEdit i.k e.k' := by
  obtain ⟨e', u'', hr, -, -, hm⟩ := h
  cases hr
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok v =>
    obtain ⟨-, -, -, -, -, -, rg, st, hk, -⟩ := hm
    exact ⟨rg, st, i.k.lazyFree, i.k.stackReserve, i.k.brk, hk⟩
  | err n =>
    obtain ⟨-, -, hk⟩ := hm
    rw [hk]; exact spaceRowEdit_refl _

theorem mprotectRow_framed (h : mprotectRow i (.done e u')) : e.Framed i.user u' := by
  obtain ⟨e', u'', hr, hf, -⟩ := h
  cases hr; exact hf

theorem mprotectRow_spaceEdit (h : mprotectRow i (.done e u')) : SpaceRowEdit i.k e.k' := by
  obtain ⟨e', u'', hr, -, -, -, rg, hk, -⟩ := h
  cases hr
  exact ⟨rg, i.k.stored, i.k.lazyFree, i.k.stackReserve, i.k.brk, hk⟩

theorem brkRow_framed (h : brkRow i (.done e u')) : e.Framed i.user u' := by
  obtain ⟨e', u'', hr, hf, -⟩ := h
  cases hr; exact hf

theorem brkRow_spaceEdit (h : brkRow i (.done e u')) : SpaceRowEdit i.k e.k' := by
  obtain ⟨e', u'', hr, -, -, hm⟩ := h
  cases hr
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok v =>
    rcases hm with ⟨-, -, hk⟩ | ⟨-, -, -, rg, st, hk, -⟩
    · rw [hk]; exact spaceRowEdit_refl _
    · exact ⟨rg, st, i.k.lazyFree, i.k.stackReserve, _, hk⟩
  | err n =>
    obtain ⟨-, -, hk⟩ := hm
    rw [hk]; exact spaceRowEdit_refl _

theorem madviseRow_framed (h : madviseRow i (.done e u')) : e.Framed i.user u' := by
  rcases h with ⟨e', u'', hr, hf, -⟩ | ⟨-, u'', hr⟩
  · cases hr; exact hf
  · cases hr

theorem madviseRow_spaceEdit (h : madviseRow i (.done e u')) : SpaceRowEdit i.k e.k' := by
  rcases h with ⟨e', u'', hr, -, -, -, st, lz, hk, -⟩ | ⟨-, u'', hr⟩
  · cases hr
    exact ⟨i.k.regions, st, lz, i.k.stackReserve, i.k.brk, hk⟩
  · cases hr

theorem mremapRow_framed (h : mremapRow i (.done e u')) : e.Framed i.user u' := by
  obtain ⟨e', u'', hr, hf, -⟩ := h
  cases hr; exact hf

theorem mremapRow_spaceEdit (h : mremapRow i (.done e u')) : SpaceRowEdit i.k e.k' := by
  obtain ⟨e', u'', hr, -, -, hm⟩ := h
  cases hr
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok a =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, rg, st, hk, -⟩ := hm
    exact ⟨rg, st, i.k.lazyFree, i.k.stackReserve, i.k.brk, hk⟩
  | err n =>
    obtain ⟨-, -, hk⟩ := hm
    rw [hk]; exact spaceRowEdit_refl _

/-- The output part of `RowsKeepOutput` for a space row. -/
theorem SpaceRowEdit.keepsOutput {k k' : LinuxK} (h : SpaceRowEdit k k') :
    k'.written = k.written ∧ k'.stdoutObj = k.stdoutObj ∧ k'.stderrObj = k.stderrObj :=
  ⟨h.keeps.1, h.keeps.2.1, h.keeps.2.2.1⟩

end OSWitness.Linux
end
