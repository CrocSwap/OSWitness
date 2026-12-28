/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.TableLaws
public import OSWitness.Linux.Calls.SpaceRowFacts
public import OSWitness.Linux.Calls.MmapFamilyLaws
public import OSWitness.Linux.RowGhostB5
/-!
# `RowGood false` for the B1, B4 and B5 rows (sve-byte share of the `linuxCalls` sweep)

For B2's lift (`TableLaws`): each of the six space rows (B1), six signal rows (B4) and ten lifecycle rows (B5) is
framed, keeps the regions outside its map edits and their top-byte aliases, keeps the output and keeps the footprint
registry. The space rows edit only the space fields (`SpaceRowEdit`); the others edit no region, output or registry
field.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
namespace TableLaws
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-! ## B1: the space rows -/

theorem spaceEdit_good {out : Bool} {i : CallInput LinuxK Nat} {e : CallEffect LinuxK}
    {u' : UserSide} (hf : e.Framed i.user u') (hr : space.RegionsConfined i.k e)
    (hs : SpaceRowEdit i.k e.k') :
    e.FramedSsbs i.user u' ∧ space.RegionsConfined i.k e ∧ (out = false → OutKept i.k e.k') ∧
      OwnerKept i.k e.k' :=
  have hk := hs.keeps
  ⟨hf.2, hr, fun _ => ⟨hk.1, hk.2.1, hk.2.2.1⟩, ⟨hk.2.2.2.1, hk.2.2.2.2.1⟩⟩

theorem mmapRow_good : RowGood false mmapRow := fun _ _ _ h =>
  spaceEdit_good (mmapRow_framed h) (mmapRow_regionsConfined h) (mmapRow_spaceEdit h)
theorem munmapRow_good : RowGood false munmapRow := fun _ _ _ h =>
  spaceEdit_good (munmapRow_framed h) (munmapRow_regionsConfined h) (munmapRow_spaceEdit h)
theorem mprotectRow_good : RowGood false mprotectRow := fun _ _ _ h =>
  spaceEdit_good (mprotectRow_framed h) (mprotectRow_regionsConfined h) (mprotectRow_spaceEdit h)
theorem brkRow_good : RowGood false brkRow := fun _ _ _ h =>
  spaceEdit_good (brkRow_framed h) (brkRow_regionsConfined h) (brkRow_spaceEdit h)
theorem madviseRow_good : RowGood false madviseRow := fun _ _ _ h =>
  spaceEdit_good (madviseRow_framed h) (madviseRow_regionsConfined h) (madviseRow_spaceEdit h)
theorem mremapRow_good : RowGood false mremapRow := fun _ _ _ h =>
  spaceEdit_good (mremapRow_framed h) (mremapRow_regionsConfined h) (mremapRow_spaceEdit h)

/-! ## B5: the lifecycle rows -/

theorem exitRow_good : RowGood false exitRow := fun _ _ _ h => nomatch h

theorem exitGroupRow_good : RowGood false exitGroupRow := fun _ _ _ h => nomatch h

theorem setTidAddressRow_good : RowGood false setTidAddressRow := by
  rintro i e u' ⟨u'', h, hf⟩
  cases h; exact good_of_tame hf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setRobustListRow_good : RowGood false setRobustListRow := by
  rintro i e u' ⟨u'', ⟨-, h, hf⟩ | ⟨-, h, hf⟩⟩ <;> cases h <;>
    exact good_of_tame hf ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem waitShape_good (outs errOuts : List Buffer) :
    RowGood false (fun i r => WaitShape i outs errOuts r) := by
  rintro i e u' (⟨-, h | ⟨_, _, h, -⟩⟩ | ⟨e', u'', h, hf, -, -, ch, hk, -⟩)
  · cases h
  · cases h
  · cases h; exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem wait4Row_good : RowGood false wait4Row := fun i e u' h => waitShape_good _ _ i e u' h

theorem waitidRow_good : RowGood false waitidRow := fun i e u' h => waitShape_good _ _ i e u' h

theorem cloneEffect_good (flags : BitVec 64) (pw : List Buffer) (sp tls ctid : BitVec 64) :
    RowGood false (fun i r => cloneEffect i flags pw sp tls ctid r) := by
  rintro i e u' (⟨_, h⟩ | ⟨e', u'', h, hf, -, hm⟩)
  · cases h
  · cases h
    refine good_of_tame hf ?_
    generalize hret : e.ret = ret at hm
    cases ret with
    | ok v =>
      obtain ⟨-, -, -, fds, -, hth, hpr⟩ := hm
      cases hfl : flags.getLsbD 16
      · obtain ⟨ch, hk, -⟩ := hpr hfl
        rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [hth hfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | err n =>
      obtain ⟨-, -, hk⟩ := hm
      rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cloneRow_good : RowGood false cloneRow :=
  fun i e u' h => cloneEffect_good _ _ _ _ _ i e u' h

theorem clone3Row_good : RowGood false clone3Row := by
  rintro i e u' (⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, h⟩ | ⟨e', u'', h, hf, -, -, hk, -⟩)
  · exact cloneEffect_good _ _ _ _ _ i e u' h
  · cases h; exact good_of_eq hf hk

theorem futexRow_good : RowGood false futexRow := by
  intro i e u' h
  unfold futexRow at h
  dsimp only at h
  split at h
  · obtain ⟨e', u'', hd, ⟨-, -, hk, hf⟩, -⟩ := h
    cases hd; exact good_of_eq hf hk
  · split at h
    · rcases h with ⟨h, -⟩ | ⟨_, _, h⟩ | ⟨e', u'', hd, ⟨-, -, hk, hf⟩, -⟩
      · cases h
      · cases h
      · cases hd; exact good_of_eq hf hk
    · split at h
      · obtain ⟨e', u'', hd, -, -, hf, ⟨W, hk, -⟩, -⟩ := h
        cases hd; exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨e', u'', hd, -, hf, -, W, hk⟩
        · cases h
        · cases h
        · cases hd; exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem rseqRow_good : RowGood false rseqRow := by
  intro i e u' h
  obtain ⟨e', u'', hd, hf, -, -, hm⟩ := h
  cases hd
  refine good_of_tame hf ?_
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok v =>
    obtain ⟨-, reg, hk, -⟩ := hm
    rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | err n =>
    obtain ⟨-, hseg, hk, -⟩ := hm
    by_cases hc : n = EFAULT ∧ (i.args 2).getLsbD 0 = true
    · obtain ⟨ss, hss, -⟩ := hseg hc
      rw [hss]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hk hc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## B4: the signal rows -/

theorem sigactionRow_good : RowGood false sigactionRow := by
  rintro i e u' ⟨e', u'', hd, -, hf, h⟩
  cases hd
  refine good_of_tame hf ?_
  rcases h with ⟨-, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ |
    ⟨-, -, -, -, ⟨-, hk⟩ | ⟨_, _, _, _, -, -, -, -, hk⟩, -⟩ <;> rw [hk]
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | (unfold installAction; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem sigprocmaskRow_good : RowGood false sigprocmaskRow := by
  rintro i e u' ⟨e', u'', hd, -, hf, h⟩
  cases hd
  refine good_of_tame hf ?_
  rcases h with ⟨-, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ |
    ⟨-, ⟨-, hk⟩ | ⟨_, _, -, -, hk⟩, -⟩ <;> rw [hk] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sigaltstackRow_good : RowGood false sigaltstackRow := by
  rintro i e u' ⟨e', u'', hd, -, hf, h⟩
  cases hd
  refine good_of_tame hf ?_
  rcases h with ⟨-, -, -, -, hk⟩ | ⟨-, -, _, _, _, _, -, -, -, -, -, -, hk⟩ | ⟨_, -, hk, -⟩ <;>
    rw [hk] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem killRow_good : RowGood false killRow := by
  intro i e u' h
  unfold killRow at h
  dsimp only at h
  obtain ⟨e', u'', hd, hf, -, -, hm⟩ := h
  cases hd
  refine good_of_tame hf ?_
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok v =>
    have hk := hm.2.2
    split at hk
    · rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases hk with (hk | hk) | (hk | hk) <;> rw [hk] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | err n => rw [hm.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem threadKill_good (tgid : Option Int) (tid sigArg : BitVec 64) :
    RowGood false (fun i r => threadKill i tgid tid sigArg r) := by
  intro i e u' h
  obtain ⟨e', u'', hd, hf, -, -, hm⟩ := h
  cases hd
  refine good_of_tame hf ?_
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok v =>
    obtain ⟨-, -, -, hm⟩ := hm
    split at hm
    · rw [hm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases hm with (hk | hk) | (hk | hk) <;> rw [hk] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | err n => rw [hm.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tkillRow_good : RowGood false tkillRow := fun i e u' h => threadKill_good _ _ _ i e u' h

theorem tgkillRow_good : RowGood false tgkillRow := by
  rintro i e u' (⟨-, h⟩ | ⟨e', u'', hd, hf, -, -, hk, -⟩)
  · exact threadKill_good _ _ _ i e u' h
  · cases hd; exact good_of_eq hf hk

/-! ## Only prctl touches SSBS: the B4/B5 rows complete with `ssbs = none` -/

theorem exitRow_ssbs : ∀ i e u', exitRow i (.done e u') → e.ssbs = none := fun _ _ _ h => nomatch h

theorem exitGroupRow_ssbs : ∀ i e u', exitGroupRow i (.done e u') → e.ssbs = none :=
  fun _ _ _ h => nomatch h

theorem setTidAddressRow_ssbs : ∀ i e u', setTidAddressRow i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨u'', h, -⟩
  cases h; rfl

theorem setRobustListRow_ssbs : ∀ i e u', setRobustListRow i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨u'', ⟨-, h, -⟩ | ⟨-, h, -⟩⟩ <;> cases h <;> rfl

theorem wait4Row_ssbs : ∀ i e u', wait4Row i (.done e u') → e.ssbs = none := by
  rintro i e u' (⟨-, h | ⟨_, _, h, -⟩⟩ | ⟨e', u'', h, hf, -⟩) <;> cases h; exact hf.1

theorem waitidRow_ssbs : ∀ i e u', waitidRow i (.done e u') → e.ssbs = none := by
  rintro i e u' (⟨-, h | ⟨_, _, h, -⟩⟩ | ⟨e', u'', h, hf, -⟩) <;> cases h; exact hf.1

theorem cloneEffect_ssbs (flags : BitVec 64) (pw : List Buffer) (sp tls ctid : BitVec 64) :
    ∀ i e u', cloneEffect i flags pw sp tls ctid (.done e u') → e.ssbs = none := by
  rintro i e u' (⟨_, h⟩ | ⟨e', u'', h, hf, -⟩) <;> cases h; exact hf.1

theorem cloneRow_ssbs : ∀ i e u', cloneRow i (.done e u') → e.ssbs = none :=
  fun i e u' h => cloneEffect_ssbs _ _ _ _ _ i e u' h

theorem clone3Row_ssbs : ∀ i e u', clone3Row i (.done e u') → e.ssbs = none := by
  rintro i e u' (⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, h⟩ | ⟨e', u'', h, hf, -⟩)
  · exact cloneEffect_ssbs _ _ _ _ _ i e u' h
  · cases h; exact hf.1

theorem futexRow_ssbs : ∀ i e u', futexRow i (.done e u') → e.ssbs = none := by
  intro i e u' h
  unfold futexRow at h
  dsimp only at h
  split at h
  · obtain ⟨e', u'', hd, ⟨-, -, -, hf⟩, -⟩ := h
    cases hd; exact hf.1
  · split at h
    · rcases h with ⟨h, -⟩ | ⟨_, _, h⟩ | ⟨e', u'', hd, ⟨-, -, -, hf⟩, -⟩
      · cases h
      · cases h
      · cases hd; exact hf.1
    · split at h
      · obtain ⟨e', u'', hd, -, -, hf, -⟩ := h
        cases hd; exact hf.1
      · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨e', u'', hd, -, hf, -⟩
        · cases h
        · cases h
        · cases hd; exact hf.1

theorem rseqRow_ssbs : ∀ i e u', rseqRow i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, hf, -⟩
  cases hd; exact hf.1

theorem sigactionRow_ssbs : ∀ i e u', sigactionRow i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, hf, -⟩
  cases hd; exact hf.1

theorem sigprocmaskRow_ssbs : ∀ i e u', sigprocmaskRow i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, hf, -⟩
  cases hd; exact hf.1

theorem sigaltstackRow_ssbs : ∀ i e u', sigaltstackRow i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, hf, -⟩
  cases hd; exact hf.1

theorem killRow_ssbs : ∀ i e u', killRow i (.done e u') → e.ssbs = none := by
  intro i e u' h
  unfold killRow at h
  dsimp only at h
  obtain ⟨e', u'', hd, hf, -⟩ := h
  cases hd; exact hf.1

theorem threadKill_ssbs (tgid : Option Int) (tid sigArg : BitVec 64) :
    ∀ i e u', threadKill i tgid tid sigArg (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, hf, -⟩
  cases hd; exact hf.1

theorem tkillRow_ssbs : ∀ i e u', tkillRow i (.done e u') → e.ssbs = none :=
  fun i e u' h => threadKill_ssbs _ _ _ i e u' h

theorem tgkillRow_ssbs : ∀ i e u', tgkillRow i (.done e u') → e.ssbs = none := by
  rintro i e u' (⟨-, h⟩ | ⟨e', u'', hd, hf, -⟩)
  · exact threadKill_ssbs _ _ _ i e u' h
  · cases hd; exact hf.1

end TableLaws
end OSWitness.Linux
end
