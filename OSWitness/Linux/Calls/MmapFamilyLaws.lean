/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.Mmap
public import OSWitness.Linux.Calls.Munmap
public import OSWitness.Linux.Calls.Mprotect
public import OSWitness.Linux.Calls.Brk
public import OSWitness.Linux.Calls.Madvise
public import OSWitness.Linux.Calls.Mremap
/-!
# C1 family laws for the Linux map-edit rows (B1)

Each of the six address-space rows edits the region set only inside its `mapEdits`
(`AddrSpaceSpec.RegionsConfined`, the per-row part of the spine law `RegionsFramed`, A-F1), and
the residency step of `Linux.space` keeps the region set and the exec rights (the space part of
`ResidencyFrame`, E-1).
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem not_contains_of_single {b : Buffer} {va : VA} (h : ¬ InBuffers [b] va) :
    ¬ b.Contains va :=
  fun c => h ⟨b, List.mem_singleton.mpr rfl, c⟩

theorem not_contains_of_pair {b c : Buffer} {va : VA} (h : ¬ InBuffers [b, c] va) :
    ¬ b.Contains va ∧ ¬ c.Contains va :=
  ⟨fun x => h ⟨b, by simp, x⟩, fun x => h ⟨c, by simp, x⟩⟩

variable {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}

theorem mmapRow_regionsConfined (h : mmapRow i (.done e u')) : space.RegionsConfined i.k e := by
  obtain ⟨e', u'', hr, -, -, hc⟩ := h
  cases hr
  intro va hva
  show e.k'.regions va = i.k.regions va
  generalize hret : e.ret = ret at hc
  cases ret with
  | ok a =>
    obtain ⟨-, -, -, -, hme, -, -, -, out, -⟩ := hc
    rw [hme] at hva
    exact (out va (not_contains_of_single hva)).1
  | err n =>
    obtain ⟨-, -, hk, -⟩ := hc
    rw [hk]

theorem munmapRow_regionsConfined (h : munmapRow i (.done e u')) :
    space.RegionsConfined i.k e := by
  obtain ⟨e', u'', hr, -, -, hc⟩ := h
  cases hr
  intro va hva
  show e.k'.regions va = i.k.regions va
  generalize hret : e.ret = ret at hc
  cases ret with
  | ok v =>
    obtain ⟨-, -, -, hme, -, -, rg, st, hk, hall⟩ := hc
    rw [hme] at hva
    rw [hk]
    exact ((hall va).2.2 (not_contains_of_single hva)).1
  | err n =>
    obtain ⟨-, -, hk⟩ := hc
    rw [hk]

theorem mprotectRow_regionsConfined (h : mprotectRow i (.done e u')) :
    space.RegionsConfined i.k e := by
  obtain ⟨e', u'', hr, -, -, hme, rg, hk, out, -⟩ := h
  cases hr
  intro va hva
  show e.k'.regions va = i.k.regions va
  rw [hme] at hva
  rw [hk]
  exact out va (not_contains_of_single hva)

theorem brkRow_regionsConfined (h : brkRow i (.done e u')) : space.RegionsConfined i.k e := by
  obtain ⟨e', u'', hr, -, -, hc⟩ := h
  cases hr
  intro va hva
  show e.k'.regions va = i.k.regions va
  generalize hret : e.ret = ret at hc
  cases ret with
  | ok v =>
    rcases hc with ⟨-, -, hk⟩ | ⟨-, -, hme, rg, st, hk, hall⟩
    · rw [hk]
    · rw [hme] at hva
      rw [hk]
      exact ((hall va).1 (not_contains_of_single hva)).1
  | err n =>
    obtain ⟨-, -, hk⟩ := hc
    rw [hk]

theorem madviseRow_regionsConfined (h : madviseRow i (.done e u')) :
    space.RegionsConfined i.k e := by
  rcases h with ⟨e', u'', hr, -, -, -, st, lz, hk, -⟩ | ⟨-, _, hr⟩
  · cases hr
    intro va _
    show e.k'.regions va = i.k.regions va
    rw [hk]
  · cases hr

theorem mremapRow_regionsConfined (h : mremapRow i (.done e u')) :
    space.RegionsConfined i.k e := by
  obtain ⟨e', u'', hr, -, -, hc⟩ := h
  cases hr
  intro va hva
  show e.k'.regions va = i.k.regions va
  generalize hret : e.ret = ret at hc
  cases ret with
  | ok a =>
    obtain ⟨-, -, -, -, -, hme, -, -, -, -, rg, st, hk, out, -⟩ := hc
    rw [hme] at hva
    obtain ⟨no, nn⟩ := not_contains_of_pair hva
    rw [hk]
    exact (out va no nn).1
  | err n =>
    obtain ⟨-, -, hk⟩ := hc
    rw [hk]

/-- The C1 rows by arm64 call number, for the Linux call table (B6 integration). -/
noncomputable def spaceRows (n : Nat) : Option (CallRow LinuxK Nat) :=
  if n = nrMmap then some mmapRow
  else if n = nrMunmap then some munmapRow
  else if n = nrMprotect then some mprotectRow
  else if n = nrBrk then some brkRow
  else if n = nrMadvise then some madviseRow
  else if n = nrMremap then some mremapRow
  else none

/-- `RegionsFramed` for the C1 rows: every completed map-edit call changes the region set only
inside its `mapEdits`. -/
theorem spaceRows_regionsConfined (n : Nat) (row : CallRow LinuxK Nat)
    (hn : spaceRows n = some row) (i : CallInput LinuxK Nat) (e : CallEffect LinuxK)
    (u' : UserSide) (h : row i (.done e u')) : space.RegionsConfined i.k e := by
  unfold spaceRows at hn
  split at hn
  · cases hn; exact mmapRow_regionsConfined h
  split at hn
  · cases hn; exact munmapRow_regionsConfined h
  split at hn
  · cases hn; exact mprotectRow_regionsConfined h
  split at hn
  · cases hn; exact brkRow_regionsConfined h
  split at hn
  · cases hn; exact madviseRow_regionsConfined h
  split at hn
  · cases hn; exact mremapRow_regionsConfined h
  cases hn

/-- E-1, space part: a residency step sets `stored` and `lazyFree` and keeps the regions, the exec
rights and the stack growth pages. -/
theorem space_setResidency (k : LinuxK) (st : VA → Option (BitVec 8)) (lz : VA → Prop) :
    let k' := space.setResidency k st lz
    (∀ va, space.stored k' va = st va) ∧ (∀ va, space.lazyFree k' va ↔ lz va) ∧
    (∀ va, space.region k' va = space.region k va) ∧
    (∀ va, space.execAllowed k' va ↔ space.execAllowed k va) ∧
    (∀ va, k'.stackReserve va ↔ k.stackReserve va) :=
  ⟨fun _ => rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

end OSWitness.Linux
end
