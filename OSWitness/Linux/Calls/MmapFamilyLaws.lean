/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.MmapFamilyLawsDefs
/-!
# C1 family laws for the Linux map-edit rows (B1)

Each of the six address-space rows edits regions only in its `mapEdits` and top-byte aliases
(`AddrSpaceSpec.RegionsConfined`, the per-row part of the spine law `RegionsFramed`, A-F1), and the residency step
of `Linux.space` keeps the region set and the exec rights (the space part of `ResidencyFrame`, E-1).
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem not_containsT_of_single {b : Buffer} {va : VA} (h : ¬ InBuffersT [b] va) :
    ¬ b.ContainsT va :=
  fun ⟨w, c, a⟩ => h ⟨w, ⟨b, List.mem_singleton.mpr rfl, c⟩, a⟩

theorem not_containsT_of_pair {b c : Buffer} {va : VA} (h : ¬ InBuffersT [b, c] va) :
    ¬ b.ContainsT va ∧ ¬ c.ContainsT va :=
  ⟨fun ⟨w, x, a⟩ => h ⟨w, ⟨b, by simp, x⟩, a⟩, fun ⟨w, x, a⟩ => h ⟨w, ⟨c, by simp, x⟩, a⟩⟩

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
    exact (out va (not_containsT_of_single hva)).1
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
    exact ((hall va).2.2 (not_containsT_of_single hva)).1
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
  exact out va (not_containsT_of_single hva)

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
      exact ((hall va).1 (not_containsT_of_single hva)).1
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
    obtain ⟨-, -, -, -, -, hme, -, -, -, -, -, rg, st, sr, hk, out, -⟩ := hc
    rw [hme] at hva
    obtain ⟨no, nn⟩ := not_containsT_of_pair hva
    rw [hk]
    exact (out va no nn).1
  | err n =>
    obtain ⟨-, -, hk⟩ := hc
    rw [hk]

/-- `RegionsFramed` for the address-space rows: every completed map-edit call changes the region set only in its
`mapEdits` and their top-byte aliases. -/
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
