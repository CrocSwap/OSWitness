/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Exit
public import OSWitness.Linux.ExitTid
public import OSWitness.Linux.Wait
public import OSWitness.Linux.Calls.Futex
public import OSWitness.Linux.RseqRow
public import OSWitness.Linux.Kill
public import OSWitness.Linux.Calls.Sigaction
public import OSWitness.Linux.Calls.Sigprocmask
public import OSWitness.Linux.Calls.Sigaltstack
/-!
# B5 rows keep the ghost thread state (for `FootprintsByCalls`, `FootprintCallsDetermined`)

Footprints and sync locations are `owner`/`syncSet` (Linux/Threads.lean), which only the A-F7c
ghost steps change. Every B5 row (and kill/tkill/tgkill) keeps both.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- A row keeps the ghost thread state: footprint owners and the sync set. -/
def RowKeepsGhost (row : CallRow LinuxK Nat) : Prop :=
  ∀ i e u', row i (.done e u') → e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet

theorem exitRow_keepsGhost : RowKeepsGhost exitRow := fun _ _ _ h => nomatch h

theorem exitGroupRow_keepsGhost : RowKeepsGhost exitGroupRow := fun _ _ _ h => nomatch h

theorem setTidAddressRow_keepsGhost : RowKeepsGhost setTidAddressRow := by
  rintro i e u' ⟨u'', h, -⟩
  cases h; exact ⟨rfl, rfl⟩

theorem setRobustListRow_keepsGhost : RowKeepsGhost setRobustListRow := by
  rintro i e u' ⟨u'', ⟨-, h, -⟩ | ⟨-, h, -⟩⟩ <;> cases h <;> exact ⟨rfl, rfl⟩

theorem waitShape_keepsGhost (outs errOuts : List Buffer) (i : CallInput LinuxK Nat)
    (e : CallEffect LinuxK) (u' : UserSide) (h : WaitShape i outs errOuts (.done e u')) :
    e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet := by
  rcases h with ⟨-, h | ⟨_, _, h, -⟩⟩ | ⟨e', u'', h, -, -, -, ch, hk, -⟩
  · cases h
  · cases h
  · cases h; rw [hk]; exact ⟨rfl, rfl⟩

theorem wait4Row_keepsGhost : RowKeepsGhost wait4Row :=
  fun i e u' h => waitShape_keepsGhost _ _ i e u' h

theorem waitidRow_keepsGhost : RowKeepsGhost waitidRow :=
  fun i e u' h => waitShape_keepsGhost _ _ i e u' h

theorem cloneEffect_keepsGhost (i : CallInput LinuxK Nat) (flags : BitVec 64) (pw : List Buffer)
    (sp tls ctid : BitVec 64) (e : CallEffect LinuxK) (u' : UserSide)
    (h : cloneEffect i flags pw sp tls ctid (.done e u')) :
    e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet := by
  rcases h with ⟨_, h⟩ | ⟨e', u'', h, -, -, hm⟩
  · cases h
  · cases h
    generalize hret : e.ret = ret at hm
    cases ret with
    | ok v =>
      obtain ⟨-, -, -, fds, -, hth, hpr⟩ := hm
      cases hf : flags.getLsbD 16
      · obtain ⟨ch, hk, -⟩ := hpr hf
        rw [hk]; exact ⟨rfl, rfl⟩
      · rw [hth hf]; exact ⟨rfl, rfl⟩
    | err n =>
      obtain ⟨-, -, hk⟩ := hm
      rw [hk]; exact ⟨rfl, rfl⟩

theorem cloneRow_keepsGhost : RowKeepsGhost cloneRow :=
  fun i e u' h => cloneEffect_keepsGhost i _ _ _ _ _ e u' h

theorem clone3Row_keepsGhost : RowKeepsGhost clone3Row := by
  rintro i e u' (⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, h⟩ | ⟨e', u'', h, -, -, -, hk, -⟩)
  · exact cloneEffect_keepsGhost i _ _ _ _ _ e u' h
  · cases h; rw [hk]; exact ⟨rfl, rfl⟩

theorem futexRow_keepsGhost : RowKeepsGhost futexRow := by
  intro i e u' h
  unfold futexRow at h
  dsimp only at h
  split at h
  · obtain ⟨e', u'', hd, ⟨-, -, hk, -⟩, -⟩ := h
    cases hd; rw [hk]; exact ⟨rfl, rfl⟩
  · split at h
    · rcases h with ⟨h, -⟩ | ⟨_, _, h⟩ | ⟨e', u'', hd, ⟨-, -, hk, -⟩, -⟩
      · cases h
      · cases h
      · cases hd; rw [hk]; exact ⟨rfl, rfl⟩
    · split at h
      · obtain ⟨e', u'', hd, -, -, -, ⟨W, hk, -⟩, -⟩ := h
        cases hd; rw [hk]; exact ⟨rfl, rfl⟩
      · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨e', u'', hd, -, -, -, W, hk⟩
        · cases h
        · cases h
        · cases hd; rw [hk]; exact ⟨rfl, rfl⟩

theorem rseqRow_keepsGhost : RowKeepsGhost rseqRow := by
  intro i e u' h
  obtain ⟨e', u'', hd, -, -, -, hm⟩ := h
  cases hd
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok v =>
    obtain ⟨-, reg, hk, -⟩ := hm
    rw [hk]; exact ⟨rfl, rfl⟩
  | err n =>
    obtain ⟨-, hf, hk, -⟩ := hm
    by_cases hc : n = EFAULT ∧ (i.args 2).getLsbD 0 = true
    · obtain ⟨ss, hss, -⟩ := hf hc
      rw [hss]; exact ⟨rfl, rfl⟩
    · rw [hk hc]; exact ⟨rfl, rfl⟩

theorem signalCall_keepsGhost (i : CallInput LinuxK Nat) (okK : LinuxK → Prop)
    (hok : ∀ k', okK k' → k'.owner = i.k.owner ∧ k'.syncSet = i.k.syncSet)
    (e : CallEffect LinuxK) (u' : UserSide) (h : SignalCall i okK (.done e u')) :
    e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet := by
  obtain ⟨e', u'', hd, -, -, -, hm⟩ := h
  cases hd
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok v => exact hok _ hm.2.2
  | err n => rw [hm.2]; exact ⟨rfl, rfl⟩

theorem sentProc_keepsGhost {k k' : LinuxK} {sig : Nat} (h : SentProc k k' sig) :
    k'.owner = k.owner ∧ k'.syncSet = k.syncSet := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem sentThr_keepsGhost {k k' : LinuxK} {tid sig : Nat} (h : SentThr k k' tid sig) :
    k'.owner = k.owner ∧ k'.syncSet = k.syncSet := by
  rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem killRow_keepsGhost : RowKeepsGhost killRow := by
  intro i e u' h
  unfold killRow at h
  dsimp only at h
  refine signalCall_keepsGhost i _ (fun k' hk => ?_) e u' h
  split at hk
  · rw [hk]; exact ⟨rfl, rfl⟩
  · exact sentProc_keepsGhost hk

theorem threadKill_keepsGhost (i : CallInput LinuxK Nat) (tgid : Option Int) (tid sigArg : BitVec 64)
    (e : CallEffect LinuxK) (u' : UserSide) (h : threadKill i tgid tid sigArg (.done e u')) :
    e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet := by
  obtain ⟨e', u'', hd, -, -, -, hm⟩ := h
  cases hd
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok v =>
    obtain ⟨-, -, -, hm⟩ := hm
    split at hm
    · rw [hm]; exact ⟨rfl, rfl⟩
    · exact sentThr_keepsGhost hm
  | err n => rw [hm.2]; exact ⟨rfl, rfl⟩

theorem tkillRow_keepsGhost : RowKeepsGhost tkillRow :=
  fun i e u' h => threadKill_keepsGhost i _ _ _ e u' h

theorem tgkillRow_keepsGhost : RowKeepsGhost tgkillRow := by
  rintro i e u' (⟨-, h⟩ | ⟨e', u'', hd, -, -, -, hk, -⟩)
  · exact threadKill_keepsGhost i _ _ _ e u' h
  · cases hd; rw [hk]; exact ⟨rfl, rfl⟩

/-! B4's signal-state rows (proofs only; the rows are B4's). -/

theorem sigactionRow_keepsGhost : RowKeepsGhost sigactionRow := by
  rintro i e u' ⟨e', u'', hd, -, -, h⟩
  cases hd
  rcases h with ⟨-, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ |
    ⟨-, -, -, -, ⟨-, hk⟩ | ⟨_, _, _, _, -, -, -, -, hk⟩, -⟩ <;> rw [hk]
  all_goals first
    | exact ⟨rfl, rfl⟩
    | (unfold installAction; split <;> exact ⟨rfl, rfl⟩)

theorem sigprocmaskRow_keepsGhost : RowKeepsGhost sigprocmaskRow := by
  rintro i e u' ⟨e', u'', hd, -, -, h⟩
  cases hd
  rcases h with ⟨-, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ |
    ⟨-, ⟨-, hk⟩ | ⟨_, _, -, -, hk⟩, -⟩ <;> rw [hk] <;> exact ⟨rfl, rfl⟩

theorem sigaltstackRow_keepsGhost : RowKeepsGhost sigaltstackRow := by
  rintro i e u' ⟨e', u'', hd, -, -, h⟩
  cases hd
  rcases h with ⟨-, -, -, -, hk⟩ | ⟨-, -, _, _, _, _, -, -, -, -, -, -, hk⟩ | ⟨_, -, hk, -⟩ <;>
    rw [hk] <;> exact ⟨rfl, rfl⟩

end OSWitness.Linux
end
