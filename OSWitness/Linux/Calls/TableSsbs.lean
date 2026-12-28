/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.TableLawsLift
public import OSWitness.Linux.Calls.SpaceRowFacts
/-!
# Only `prctl` option 53 sets SSBS (burn-3 S1 on the D1654 re-freeze; F-B7-1)

Every row of `linuxCalls` other than `prctl` states the strict frame, so its completed results
have `e.ssbs = none`. `prctl`'s results have `e.ssbs = none` unless they are a successful option 53
(`PrctlSsbs`). So `linuxCalls_ssbs_only_prctl53`: a completed call result that edits SSBS is
call 167 with option 53 (`fdArg`, the `int option` the kernel reads) and returns 0.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
namespace TableLaws
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-! ## B2 templates and rows: strict frame, so `ssbs = none` -/

theorem keepRow_ssbs (o : (Fin 6 → BitVec 64) → List Buffer)
    (ok : CallInput LinuxK Nat → BitVec 64 → Prop) (errnos : List Nat) :
    ∀ i e u', keepRow o ok errnos i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, -, hf, -⟩; cases hd; exact hf.1

theorem keepWait_ssbs (o : (Fin 6 → BitVec 64) → List Buffer)
    (ok : CallInput LinuxK Nat → BitVec 64 → Prop) (errnos : List Nat) :
    ∀ i e u', keepWait o ok errnos i (.done e u') → e.ssbs = none := by
  rintro i e u' (h | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact keepRow_ssbs o ok errnos i e u' h
  all_goals cases hd

theorem queryRow_ssbs (o : (Fin 6 → BitVec 64) → List Buffer) (errnos : List Nat) :
    ∀ i e u', queryRow o errnos i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, -, hf, -⟩; cases hd; exact hf.1

theorem outRead_ssbs (buf len : Fin 6) (errnos : List Nat) :
    ∀ i e u', outRead buf len errnos i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, -, hf, -⟩; cases hd; exact hf.1

theorem opaqueKeep_ssbs (buf len : Fin 6) (errnos : List Nat) :
    ∀ i e u', opaqueKeep buf len errnos i (.done e u') → e.ssbs = none := by
  rintro i e u' (h | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact outRead_ssbs buf len errnos i e u' h
  all_goals cases hd

theorem identity_ssbs (value : LinuxK → Nat → BitVec 64) :
    ∀ i e u', identity value i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨u'', hd, -⟩; cases hd; rfl

theorem fdCreate_ssbs (o : Option Buffer) (install : CallInput LinuxK Nat → BitVec 64 → LinuxK → Prop) :
    ∀ i e u', fdCreate o install i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, hf, -⟩; cases hd; exact hf.1

theorem mlockallRow_ssbs : ∀ i e u', mlockallRow i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, hf, -⟩; cases hd; exact hf.1

theorem unmodelledRow_ssbs (o : Bool) :
    ∀ i e u', unmodelledRow o i (.done e u') → e.ssbs = none := by
  rintro i e u' (⟨e', u'', hd, hf, -⟩ | ⟨_, hd⟩ | ⟨_, _, _, hd⟩)
  · cases hd; exact hf.1
  all_goals cases hd

theorem uncoveredRow_ssbs (c : UnmodelledCall) :
    ∀ i e u', uncoveredRow c i (.done e u') → e.ssbs = none := by
  intro i e u' h
  exact unmodelledRow_ssbs c.output i e u' (uncoveredRow_done h)

/-- A change of the kernel state after the call doesn't edit SSBS. -/
theorem andThen_ssbs {row : CallRow LinuxK Nat} {R : CallInput LinuxK Nat → LinuxK → LinuxK → Prop}
    (h : ∀ i e u', row i (.done e u') → e.ssbs = none) :
    ∀ i e u', row.andThen R i (.done e u') → e.ssbs = none := by
  rintro i e u' (⟨e₀, u₀, k', hr, -, hd⟩ | ⟨hn, -⟩)
  · cases hd; exact h i e₀ u' hr
  · exact absurd rfl (hn e u')

theorem setIdsRow_ssbs (R : CallInput LinuxK Nat → Ids → Ids → Prop) :
    ∀ i e u', setIdsRow R i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, hf, -⟩; cases hd; exact hf.1

theorem setFsRow_ssbs (get : Ids → BitVec 32) (R : CallInput LinuxK Nat → Ids → Ids → Prop) :
    ∀ i e u', setFsRow get R i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', v, hd, -, hf, -⟩; cases hd; exact hf.1

theorem getIdRow_ssbs (get : Ids → BitVec 32) : ∀ i e u', getIdRow get i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', v, hd, -, -, hf, -⟩; cases hd; exact hf.1

theorem getThreeRow_ssbs (get : Ids → IdSet) : ∀ i e u', getThreeRow get i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, -, hf, -⟩; cases hd; exact hf.1

theorem getgroupsRow_ssbs : ∀ i e u', getgroupsRow i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, -, hf, -⟩; cases hd; exact hf.1

theorem execveRow_ssbs : ∀ i e u', execveRow i (.done e u') → e.ssbs = none := by
  refine andThen_ssbs ?_
  rintro i e u' (⟨_, _, _, hd, -⟩ | ⟨e', u'', hd, -, -, hf, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩ | hd)
  · cases hd
  · cases hd; exact hf.1
  all_goals cases hd

theorem idRowList_ssbs : ∀ p ∈ idRowList, ∀ i e u', p.2 i (.done e u') → e.ssbs = none := by
  simp only [idRowList, List.forall_mem_cons]
  exact ⟨setIdsRow_ssbs _, setIdsRow_ssbs _, setIdsRow_ssbs _, setIdsRow_ssbs _,
    setIdsRow_ssbs _, getThreeRow_ssbs _, setIdsRow_ssbs _, getThreeRow_ssbs _, setFsRow_ssbs _ _, setFsRow_ssbs _ _,
    getgroupsRow_ssbs, setIdsRow_ssbs _, getIdRow_ssbs _, getIdRow_ssbs _, getIdRow_ssbs _, getIdRow_ssbs _,
    andThen_ssbs (unmodelledRow_ssbs false), fun _ h => nomatch h⟩

theorem readRow_ssbs : ∀ i e u', readRow i (.done e u') → e.ssbs = none := by
  refine andThen_ssbs ?_
  rintro i e u' (⟨h, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact outRead_ssbs _ _ _ i e u' h
  all_goals cases hd

theorem writeRow_ssbs : ∀ i e u', writeRow i (.done e u') → e.ssbs = none := by
  rintro i e u' (⟨e', u'', hd, -, -, hf, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · cases hd; exact hf.1
  all_goals cases hd

theorem writevRow_ssbs : ∀ i e u', writevRow i (.done e u') → e.ssbs = none := by
  rintro i e u' (⟨e', u'', hd, -, -, hf, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · cases hd; exact hf.1
  all_goals cases hd

theorem openatRow_ssbs : ∀ i e u', openatRow i (.done e u') → e.ssbs = none := by
  refine andThen_ssbs ?_
  rintro i e u' (⟨h, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact fdCreate_ssbs _ _ i e u' h
  all_goals cases hd

theorem closeRow_ssbs : ∀ i e u', closeRow i (.done e u') → e.ssbs = none := by
  refine andThen_ssbs ?_
  rintro i e u' ⟨e', u'', hd, -, -, hf, -⟩; cases hd; exact hf.1

theorem fstatRow_ssbs : ∀ i e u', fstatRow i (.done e u') → e.ssbs = none := by
  unfold fstatRow statRow; exact keepRow_ssbs _ _ _
theorem newfstatatRow_ssbs : ∀ i e u', newfstatatRow i (.done e u') → e.ssbs = none := by
  unfold newfstatatRow; exact keepWait_ssbs _ _ _

theorem clockNanosleepRow_ssbs : ∀ i e u', clockNanosleepRow i (.done e u') → e.ssbs = none := by
  rintro i e u' (⟨e', u'', hd, -, -, hf, -⟩ | ⟨_, _, _, hd, -⟩)
  · cases hd; exact hf.1
  · cases hd

theorem prlimit64Row_ssbs : ∀ i e u', prlimit64Row i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, hf, -⟩; cases hd; exact hf.1

theorem setrlimitRow_ssbs : ∀ i e u', setrlimitRow i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, hf, -⟩; cases hd; exact hf.1

theorem getrandomRow_ssbs : ∀ i e u', getrandomRow i (.done e u') → e.ssbs = none := by
  rintro i e u' (h | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact outRead_ssbs _ _ _ i e u' h
  all_goals cases hd

theorem dupRow_ssbs : ∀ i e u', dupRow i (.done e u') → e.ssbs = none :=
  fun i e u' h => fdCreate_ssbs _ _ i e u' h.1
theorem eventfd2Row_ssbs : ∀ i e u', eventfd2Row i (.done e u') → e.ssbs = none :=
  fun i e u' h => fdCreate_ssbs _ _ i e u' h.1
theorem epollCreate1Row_ssbs : ∀ i e u', epollCreate1Row i (.done e u') → e.ssbs = none :=
  fun i e u' h => fdCreate_ssbs _ _ i e u' h.1

theorem pipe2Row_ssbs : ∀ i e u', pipe2Row i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, hf, -⟩; cases hd; exact hf.1

theorem fcntlRow_ssbs : ∀ i e u', fcntlRow i (.done e u') → e.ssbs = none := by
  intro i e u' h
  unfold fcntlRow at h
  split at h
  · exact fdCreate_ssbs _ _ i e u' h.1
  · rcases h with ⟨e', u'', hd, -, -, hf, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩
    · cases hd; exact hf.1
    all_goals cases hd

theorem epollPwaitRow_ssbs : ∀ i e u', epollPwaitRow i (.done e u') → e.ssbs = none := by
  intro i e u' h
  unfold epollPwaitRow at h
  rcases h with ⟨e', u'', hd, -, -, hf, -⟩ | h
  · cases hd; exact hf.1
  · rcases h with ⟨_, hd⟩ | ⟨_, _, hd⟩ <;> cases hd

theorem seccompRow_ssbs : ∀ i e u', seccompRow i (.done e u') → e.ssbs = none := by
  rintro i e u' ⟨e', u'', hd, -, hf, -⟩; cases hd; exact hf.1

/-- `prctl`: SSBS is edited only by a successful option 53. -/
theorem prctlRow_ssbs : ∀ i e u', prctlRow i (.done e u') → e.ssbs ≠ none →
    fdArg (i.args 0) = prSetSpeculationCtrl ∧ e.ret = .ok 0#64 := by
  rintro i e u' ⟨e', u'', hd, -, ⟨-, hn⟩, -⟩ hs
  cases hd
  exact Classical.byContradiction fun h => hs (hn h)

/-! ## The registry theorem -/

/-- Each listed entry is `prctl`, or a row whose completed results never edit SSBS. -/
theorem linuxRowList_ssbs : ∀ p ∈ linuxRowList, (p.1 = nrPrctl ∧ p.2 = prctlRow) ∨
    ∀ i e u', p.2 i (.done e u') → e.ssbs = none := by
  rw [linuxRowList, List.forall_mem_append, List.forall_mem_append]
  refine ⟨⟨?_, fun p hp => Or.inr (idRowList_ssbs p hp)⟩, List.forall_mem_singleton.mpr (Or.inr execveRow_ssbs)⟩
  simp only [afterRowList, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨Or.inr readRow_ssbs, Or.inr writeRow_ssbs, Or.inr openatRow_ssbs, Or.inr closeRow_ssbs,
    Or.inr fstatRow_ssbs, Or.inr newfstatatRow_ssbs, Or.inr (queryRow_ssbs _ _),
    Or.inr (queryRow_ssbs _ _), Or.inr clockNanosleepRow_ssbs, Or.inr (queryRow_ssbs _ _),
    Or.inr (queryRow_ssbs _ _), Or.inr (queryRow_ssbs _ _), Or.inr (identity_ssbs _),
    Or.inr (identity_ssbs _), Or.inr (queryRow_ssbs _ _), Or.inr prlimit64Row_ssbs,
    Or.inr getrandomRow_ssbs, Or.inr dupRow_ssbs, Or.inr eventfd2Row_ssbs,
    Or.inr epollCreate1Row_ssbs, Or.inr pipe2Row_ssbs, Or.inr fcntlRow_ssbs,
    Or.inr (andThen_ssbs (unmodelledRow_ssbs true)), Or.inr (keepWait_ssbs _ _ _),
    Or.inr (andThen_ssbs (opaqueKeep_ssbs _ _ _)),
    Or.inr (opaqueKeep_ssbs _ _ _), Or.inr (opaqueKeep_ssbs _ _ _), Or.inr (keepWait_ssbs _ _ _),
    Or.inr (keepRow_ssbs _ _ _), Or.inr epollPwaitRow_ssbs, Or.inr (andThen_ssbs (keepRow_ssbs _ _ _)),
    Or.inr mlockallRow_ssbs, Or.inr writevRow_ssbs,
    Or.inr (keepRow_ssbs _ _ _), Or.inr (keepRow_ssbs _ _ _), Or.inr (keepRow_ssbs _ _ _),
    Or.inr (keepRow_ssbs _ _ _), Or.inr (fun i e u' h => outRead_ssbs _ _ _ i e u' h),
    Or.inr (identity_ssbs _), Or.inr (keepRow_ssbs _ _ _), Or.inr (keepRow_ssbs _ _ _),
    Or.inl (by constructor <;> first | trivial | rfl), Or.inr seccompRow_ssbs,
    Or.inr fun _ _ _ h => (mmapRow_framed h).1, Or.inr fun _ _ _ h => (munmapRow_framed h).1,
    Or.inr fun _ _ _ h => (mprotectRow_framed h).1, Or.inr fun _ _ _ h => (brkRow_framed h).1,
    Or.inr fun _ _ _ h => (madviseRow_framed h).1, Or.inr fun _ _ _ h => (mremapRow_framed h).1,
    Or.inr sigactionRow_ssbs, Or.inr sigprocmaskRow_ssbs, Or.inr sigaltstackRow_ssbs,
    Or.inr killRow_ssbs, Or.inr tkillRow_ssbs, Or.inr tgkillRow_ssbs,
    Or.inr exitRow_ssbs, Or.inr exitGroupRow_ssbs, Or.inr setTidAddressRow_ssbs,
    Or.inr setRobustListRow_ssbs, Or.inr wait4Row_ssbs, Or.inr waitidRow_ssbs,
    Or.inr cloneRow_ssbs, Or.inr clone3Row_ssbs, Or.inr futexRow_ssbs, Or.inr rseqRow_ssbs,
    Or.inr (unmodelledRow_ssbs false), Or.inr (andThen_ssbs (unmodelledRow_ssbs false)),
    Or.inr (andThen_ssbs (unmodelledRow_ssbs false)), Or.inr (andThen_ssbs (unmodelledRow_ssbs false)),
    Or.inr (andThen_ssbs (unmodelledRow_ssbs false)), Or.inr (andThen_ssbs (unmodelledRow_ssbs false)),
    Or.inr (andThen_ssbs (unmodelledRow_ssbs false)), Or.inr (andThen_ssbs (unmodelledRow_ssbs false)),
    Or.inr setrlimitRow_ssbs, fun _ h => nomatch h⟩

/-- burn-3 S1: the only completed call result that edits PSTATE.SSBS is a successful
`prctl(PR_SET_SPECULATION_CTRL, …)` (call 167, option 53). -/
theorem linuxCalls_ssbs_only_prctl53
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (n : Nat)
    (row : CallRow LinuxK Nat) (h : (linuxCalls fa).row n = some row) (i : CallInput LinuxK Nat)
    (e : CallEffect LinuxK) (u' : UserSide) (hr : row i (.done e u')) (hs : e.ssbs ≠ none) :
    n = nrPrctl ∧ fdArg (i.args 0) = prSetSpeculationCtrl ∧ e.ret = .ok 0#64 := by
  change linuxRow n = some row at h
  unfold linuxRow at h
  split at h
  · rename_i row' hlk
    cases h
    rcases linuxRowList_ssbs _ (lookup_mem _ _ _ hlk) with ⟨hn, hp⟩ | hnone
    · simp only at hn hp
      subst hp
      exact ⟨hn, prctlRow_ssbs i e u' hr hs⟩
    · exact absurd (hnone i e u' hr) hs
  · split at h
    · rename_i c _
      cases h
      exact absurd (unmodelledRow_ssbs c.output i e u' hr) hs
    · obtain ⟨c, -, hrow⟩ := Option.map_eq_some_iff.mp h
      subst hrow
      exact absurd (uncoveredRow_ssbs c i e u' hr) hs

end TableLaws
end OSWitness.Linux
end
