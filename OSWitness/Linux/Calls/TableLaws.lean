/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.UnmodelledFacts
public import OSWitness.Linux.Calls.Table
public import OSWitness.Linux.Calls.TableLawsDefs
/-!
# Table-wide laws for `linuxCalls`: CallsFramed, RegionsFramed, RowsKeepOutput (B2, sve-v B6)

`RowGood out row`: every completed result of `row` is framed (`FramedSsbs`), keeps the region set outside its map
edits and their top-byte aliases, keeps the footprint registry, and, unless the row is an output call
(`out = true`), keeps the output (`written`, `stdoutObj`, `stderrObj`). Per-row `RowGood` lemmas for the per-call,
`After`, `Ids`, `Execve`, `unmodelledRow` and `uncoveredRow` rows; `TableLawsLift` combines them with `RowGoodSve`
for `linuxRowList` and proves the three laws for `linuxRow`.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
namespace TableLaws
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

theorem tame_refl (k : LinuxK) : Tame k k := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem good_of_tame {out : Bool} {i : CallInput LinuxK Nat} {e : CallEffect LinuxK}
    {u' : UserSide} (hf : e.Framed i.user u') (ht : Tame i.k e.k') :
    e.FramedSsbs i.user u' ∧ space.RegionsConfined i.k e ∧ (out = false → OutKept i.k e.k') ∧
      OwnerKept i.k e.k' :=
  ⟨hf.2, fun va _ => congrFun ht.1 va, fun _ => ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩,
    ⟨ht.2.2.2.2.1, ht.2.2.2.2.2⟩⟩

theorem good_of_eq {out : Bool} {i : CallInput LinuxK Nat} {e : CallEffect LinuxK}
    {u' : UserSide} (hf : e.Framed i.user u') (hk : e.k' = i.k) :
    e.FramedSsbs i.user u' ∧ space.RegionsConfined i.k e ∧ (out = false → OutKept i.k e.k') ∧
      OwnerKept i.k e.k' :=
  good_of_tame hf (by rw [hk]; exact tame_refl _)

/-! ## Templates -/

theorem keepRow_good (out : Bool) (o : (Fin 6 → BitVec 64) → List Buffer)
    (ok : CallInput LinuxK Nat → BitVec 64 → Prop) (errnos : List Nat) :
    RowGood out (keepRow o ok errnos) := by
  rintro i e u' ⟨e', u'', hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

theorem queryRow_good (out : Bool) (o : (Fin 6 → BitVec 64) → List Buffer) (errnos : List Nat) :
    RowGood out (queryRow o errnos) := by
  rintro i e u' ⟨e', u'', hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

theorem outRead_good (out : Bool) (buf len : Fin 6) (errnos : List Nat) :
    RowGood out (outRead buf len errnos) := by
  rintro i e u' ⟨e', u'', hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

theorem opaqueKeep_good (out : Bool) (buf len : Fin 6) (errnos : List Nat) :
    RowGood out (opaqueKeep buf len errnos) := by
  rintro i e u' (h | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact outRead_good out buf len errnos i e u' h
  all_goals cases hd

theorem identity_good (out : Bool) (value : LinuxK → Nat → BitVec 64) :
    RowGood out (identity value) := by
  rintro i e u' ⟨u'', hd, hr, hm, hmap⟩
  cases hd
  refine good_of_eq ⟨rfl, hr.symm, fun va _ => Or.inl (congrFun hm va), fun va _ => ?_⟩ rfl
  rcases hmap va (fun ⟨_, hb, _⟩ => nomatch hb) with ⟨h, -⟩ | ⟨a, b, ha, hb, hs⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨a, b, ha, hb, hs⟩)

/-- `fdCreate` whose install step is tame. -/
theorem fdCreate_good (out : Bool) (o : Option Buffer)
    (install : CallInput LinuxK Nat → BitVec 64 → LinuxK → Prop)
    (hin : ∀ i fd k', install i fd k' → Tame i.k k') : RowGood out (fdCreate o install) := by
  rintro i e u' ⟨e', u'', hd, -, hf, hm⟩
  cases hd
  rcases hret : e.ret with fd | n <;> rw [hret] at hm
  · exact good_of_tame hf (hin i fd _ hm.1)
  · exact good_of_eq hf hm.1

theorem setFd_tame (k : LinuxK) (j : Nat) (d : FileDesc) : Tame k (k.setFd j d) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem dropFd_tame (k : LinuxK) (j : Nat) : Tame k (k.dropFd j) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Rows that may also block or restart: only the done case matters. -/
theorem orBlockRestart_good (out : Bool) (row : CallRow LinuxK Nat) (h : RowGood out row) :
    RowGood out (fun i r => row i r ∨ (∃ key, r = .block key) ∨
      (∃ kind u', r = .restart kind [] u')) := by
  rintro i e u' (hr | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact h i e u' hr
  all_goals cases hd

theorem RowGood.mono {row : CallRow LinuxK Nat} (b : Bool) (h : RowGood false row) : RowGood b row :=
  fun i e u' hr => let ⟨h1, h2, h3, h4⟩ := h i e u' hr; ⟨h1, h2, fun _ => h3 rfl, h4⟩

/-! ## B2 rows -/

/-- A signal that a completed call sends afterwards changes nothing that the laws speak about. -/
theorem sigAfter_good {out : Bool} {row : CallRow LinuxK Nat} {R : CallInput LinuxK Nat → LinuxK → LinuxK → Prop}
    (hR : ∀ i k k', R i k k' → ∃ σ, k' = withSig k σ) (h : RowGood out row) : RowGood out (row.andThen R) := by
  rintro i e u' (⟨e₀, u₀, k', hr, hs, hd⟩ | ⟨hn, -⟩)
  · cases hd
    obtain ⟨σ, rfl⟩ := hR _ _ _ hs
    exact h i e₀ u' hr
  · exact absurd rfl (hn e u')

theorem readRow_good : RowGood false readRow := by
  refine sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) ?_
  rintro i e u' (⟨h, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact outRead_good false 1 2 readErrnos i e u' h
  all_goals cases hd

/-- `write` is an output call: framed, regions kept. -/
theorem writeRow_good : RowGood true writeRow := by
  rintro i e u' (⟨e', u'', hd, -, hme, hf, hm⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · cases hd
    have h3 : e.k'.regions = i.k.regions ∧ e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet := by
      rcases hret : e.ret with n | errno <;> rw [hret] at hm
      · obtain ⟨d, -, -, -, -, hrest⟩ := hm
        split at hrest
        · rw [hrest.2]; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, _, _, _, _, rfl, h₁, h₂⟩ := hrest
          obtain ⟨σ, hk⟩ := sent_sig (h₁.elim Or.inl And.right) h₂
          rw [hk]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨w, σ, hk⟩ := hm.2.kept; rw [hk]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨hf.2, fun va _ => congrFun h3.1 va, ?_, h3.2⟩
    intro h; cases h
  all_goals cases hd

theorem writevRow_good : RowGood true writevRow := by
  rintro i e u' (⟨e', u'', hd, -, hme, hf, hm⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · cases hd
    have h3 : e.k'.regions = i.k.regions ∧ e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet := by
      rcases hret : e.ret with n | errno <;> rw [hret] at hm
      · obtain ⟨d, -, -, hrest⟩ := hm
        split at hrest
        · rw [hrest]; exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨_, _, _, _, rfl, h₁, h₂⟩ := hrest
          obtain ⟨σ, hk⟩ := sent_sig h₁ h₂
          rw [hk]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨w, σ, hk⟩ := hm.2.kept; rw [hk]; exact ⟨rfl, rfl, rfl⟩
    refine ⟨hf.2, fun va _ => congrFun h3.1 va, ?_, h3.2⟩
    intro h; cases h
  all_goals cases hd

theorem openatRow_good : RowGood false openatRow := by
  refine sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) ?_
  rintro i e u' (⟨h, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact fdCreate_good false none openatInstall
      (fun i fd k' ⟨_, _, d, _, _, hk⟩ => hk ▸ setFd_tame _ _ _) i e u' h
  all_goals cases hd

theorem closeRow_good : RowGood false closeRow := by
  refine sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) ?_
  rintro i e u' ⟨e', u'', hd, -, -, hf, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · exact good_of_tame hf (hm.2.2 ▸ dropFd_tame _ _)
  · rcases hm with ⟨-, -, hk⟩ | ⟨-, -, hk⟩
    · exact good_of_eq hf hk
    · exact good_of_tame hf (hk ▸ dropFd_tame _ _)

theorem fstatRow_good : RowGood false fstatRow := by
  unfold fstatRow statRow; exact keepRow_good false _ _ _
theorem newfstatatRow_good : RowGood false newfstatatRow := orBlockRestart_good false _ (keepRow_good false _ _ _)

theorem clockNanosleepRow_good : RowGood false clockNanosleepRow := by
  rintro i e u' (⟨e', u'', hd, hk, -, hf, -⟩ | ⟨_, _, _, hd, -⟩)
  · cases hd; exact good_of_eq hf hk
  · cases hd

theorem limitSet_good {out : Bool} {res : Nat} {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    (hf : e.Framed i.user u') (h : LimitSet res i.k e u') :
    e.FramedSsbs i.user u' ∧ space.RegionsConfined i.k e ∧ (out = false → OutKept i.k e.k') ∧ OwnerKept i.k e.k' := by
  obtain ⟨lim, ⟨-, hk⟩ | ⟨-, b, hb, -, -, -, -, p, -, rg, st, sr, hk, hall⟩⟩ := h
  · exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · refine ⟨hf.2, fun va out => ?_, fun _ => by rw [hk]; exact ⟨rfl, rfl, rfl⟩, by rw [hk]; exact ⟨rfl, rfl⟩⟩
    show e.k'.regions va = i.k.regions va
    rw [hb] at out
    rw [hk]
    exact ((hall va).1 fun ⟨w, hw, ha⟩ => out ⟨w, ⟨b, List.mem_singleton.mpr rfl, hw⟩, ha⟩).1

theorem prlimit64Row_good : RowGood false prlimit64Row := by
  rintro i e u' ⟨e', u'', hd, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · rcases hm.2.2 with hk | ⟨-, h⟩
    · exact good_of_eq hf hk.2
    · exact limitSet_good hf h
  · rcases hm.2 with hk | ⟨-, -, -, h⟩
    · exact good_of_eq hf hk.2
    · exact limitSet_good hf h

theorem setrlimitRow_good : RowGood false setrlimitRow := by
  rintro i e u' ⟨e', u'', hd, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · exact limitSet_good hf hm.2
  · exact good_of_eq hf hm.2.2

theorem getrandomRow_good : RowGood false getrandomRow := by
  rintro i e u' (h | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact outRead_good false 0 1 _ i e u' h
  all_goals cases hd

theorem anonInstall_tame : ∀ i fd k', anonInstall i fd k' → Tame i.k k' :=
  fun _ _ _ ⟨_, _, _, hk⟩ => hk ▸ setFd_tame _ _ _

theorem dupRow_good : RowGood false dupRow := fun i e u' h =>
  fdCreate_good false none dupInstall (fun _ _ _ ⟨_, _, _, hk⟩ => hk ▸ setFd_tame _ _ _) i e u' h.1
theorem eventfd2Row_good : RowGood false eventfd2Row := fun i e u' h =>
  fdCreate_good false none anonInstall anonInstall_tame i e u' h.1
theorem epollCreate1Row_good : RowGood false epollCreate1Row := fun i e u' h =>
  fdCreate_good false none anonInstall anonInstall_tame i e u' h.1

theorem pipe2Row_good : RowGood false pipe2Row := by
  rintro i e u' ⟨e', u'', hd, -, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · obtain ⟨-, -, rd, wr, o, -, -, -, hk⟩ := hm
    exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact good_of_eq hf hm.2

theorem fcntlRow_good : RowGood false fcntlRow := by
  intro i e u' h
  unfold fcntlRow at h
  split at h
  · exact fdCreate_good false none _ (fun _ _ _ ⟨_, _, _, hk⟩ => hk ▸ setFd_tame _ _ _) i e u' h.1
  · rcases h with ⟨e', u'', hd, hk, -, hf, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩
    · cases hd; exact good_of_eq hf hk
    all_goals cases hd

theorem unmodelledRow_good (o : Bool) : RowGood o (unmodelledRow o) := by
  rintro i e u' (⟨e', u'', hd, hf, hrc, fds, w, rg, st, lz, ds, du, mi, sh, hk, -, hw⟩ | ⟨_, hd⟩ | ⟨_, _, _, hd⟩)
  · cases hd
    refine ⟨hf.2, hrc, fun ho => ?_, by rw [hk]; exact ⟨rfl, rfl⟩⟩
    rw [hk]
    exact ⟨hw ho, rfl, rfl⟩
  all_goals cases hd

theorem uncoveredRow_good (c : UnmodelledCall) : RowGood c.output (uncoveredRow c) :=
  fun i e u' h => unmodelledRow_good c.output i e u' (uncoveredRow_done h)

/-- A change after the call that keeps what the laws speak about. -/
theorem after_good {out : Bool} {row : CallRow LinuxK Nat} {R : CallInput LinuxK Nat → LinuxK → LinuxK → Prop}
    (hR : ∀ i k k', R i k k' → Tame k k') (h : RowGood out row) : RowGood out (row.andThen R) := by
  rintro i e u' (⟨e₀, u₀, k', hr, hs, hd⟩ | ⟨hn, -⟩)
  · cases hd
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h i e₀ u' hr
    obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆⟩ := hR _ _ _ hs
    refine ⟨h₁, fun va hv => (congrFun t₁ va).trans (h₂ va hv), fun ho => ?_, t₅.trans h₄.1, t₆.trans h₄.2⟩
    obtain ⟨o₁, o₂, o₃⟩ := h₃ ho
    exact ⟨t₂.trans o₁, t₃.trans o₂, t₄.trans o₃⟩
  · exact absurd rfl (hn e u')

theorem withSig_tame (k : LinuxK) (σ : SigState) : Tame k (withSig k σ) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unlockRow_good : RowGood false unlockRow :=
  after_good (by rintro i k _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (unmodelledRow_good false)

theorem timerChangeRow_good : RowGood false timerChangeRow :=
  after_good (by rintro i k _ ⟨_, _, rfl⟩; exact withSig_tame _ _) (unmodelledRow_good false)

theorem sigtimedwaitRow_good : RowGood false sigtimedwaitRow :=
  after_good (by rintro i k _ ⟨_, _, rfl⟩; exact withSig_tame _ _) (unmodelledRow_good false)

theorem sigqueueRow_good : RowGood false sigqueueRow := by
  refine after_good ?_ (unmodelledRow_good false)
  rintro i k _ (rfl | ⟨_, _, _, _, _, _, rfl⟩ | (rfl | rfl) | ⟨_, rfl | rfl⟩)
  all_goals first | exact tame_refl _ | exact withSig_tame _ _

theorem idsChange_tame {k k' : LinuxK} {tid : Nat} {R : Ids → Ids → Prop} (h : IdsChange k tid R k') : Tame k k' := by
  obtain ⟨_, _, rfl, -⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setIdsRow_good (R : CallInput LinuxK Nat → Ids → Ids → Prop) : RowGood false (setIdsRow R) := by
  rintro i e u' ⟨e', u'', hd, -, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · exact good_of_tame hf (idsChange_tame hm.2)
  · exact good_of_eq hf hm.2

theorem setFsRow_good (get : Ids → BitVec 32) (R : CallInput LinuxK Nat → Ids → Ids → Prop) :
    RowGood false (setFsRow get R) := by
  rintro i e u' ⟨e', u'', v, hd, -, hf, -, -, -, h⟩
  cases hd; exact good_of_tame hf (idsChange_tame h)

theorem getIdRow_good (get : Ids → BitVec 32) : RowGood false (getIdRow get) := by
  rintro i e u' ⟨e', u'', v, hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

theorem getThreeRow_good (get : Ids → IdSet) : RowGood false (getThreeRow get) := by
  rintro i e u' ⟨e', u'', hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

theorem getgroupsRow_good : RowGood false getgroupsRow := by
  rintro i e u' ⟨e', u'', hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

theorem namespaceRow_good : RowGood false namespaceRow :=
  after_good (by rintro i k _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (unmodelledRow_good false)

theorem execveRow_good : RowGood false execveRow := by
  refine sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) ?_
  rintro i e u' (⟨_, _, _, hd, -⟩ | ⟨e', u'', hd, hk, -, hf, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩ | hd)
  · cases hd
  · cases hd; exact good_of_eq hf hk
  all_goals cases hd

theorem idRowList_good : ∀ p ∈ idRowList, RowGood false p.2 := by
  simp only [idRowList, List.forall_mem_cons]
  exact ⟨setIdsRow_good _, setIdsRow_good _, setIdsRow_good _, setIdsRow_good _, setIdsRow_good _,
    getThreeRow_good _, setIdsRow_good _, getThreeRow_good _, setFsRow_good _ _, setFsRow_good _ _, getgroupsRow_good,
    setIdsRow_good _, getIdRow_good _, getIdRow_good _, getIdRow_good _, getIdRow_good _, namespaceRow_good,
    fun _ h => nomatch h⟩

theorem ioctlRow_good : RowGood true ioctlRow :=
  sigAfter_good (fun _ _ _ ⟨_, _, h⟩ => ⟨_, h⟩) (unmodelledRow_good true)

theorem lseekRow_good : RowGood false lseekRow := orBlockRestart_good false _ (keepRow_good false _ _ _)
theorem faccessatRow_good : RowGood false faccessatRow := orBlockRestart_good false _ (keepRow_good false _ _ _)
theorem epollCtlRow_good : RowGood false epollCtlRow := keepRow_good false _ _ _
theorem shutdownRow_good : RowGood false shutdownRow :=
  sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) (keepRow_good false _ _ _)
theorem mlockallRow_good : RowGood false mlockallRow := by
  rintro i e u' ⟨e', u'', hd, -, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · exact good_of_tame hf (by rw [hm.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact good_of_tame hf (by rw [hm.2]; exact tame_refl _)
theorem getdents64Row_good : RowGood false getdents64Row :=
  sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) (opaqueKeep_good false _ _ _)
theorem readlinkatRow_good : RowGood false readlinkatRow := opaqueKeep_good false _ _ _
theorem getcwdRow_good : RowGood false getcwdRow := opaqueKeep_good false _ _ _

theorem epollPwaitRow_good : RowGood false epollPwaitRow := by
  intro i e u' h
  unfold epollPwaitRow at h
  rcases h with ⟨e', u'', hd, hk, -, hf, -⟩ | h
  · cases hd; exact good_of_eq hf hk
  · rcases h with ⟨_, hd⟩ | ⟨_, _, hd⟩ <;> cases hd

theorem schedSetschedulerRow_good : RowGood false schedSetschedulerRow := keepRow_good false _ _ _
theorem schedGetschedulerRow_good : RowGood false schedGetschedulerRow := keepRow_good false _ _ _
theorem schedGetparamRow_good : RowGood false schedGetparamRow := keepRow_good false _ _ _
theorem schedSetaffinityRow_good : RowGood false schedSetaffinityRow := keepRow_good false _ _ _
theorem schedGetaffinityRow_good : RowGood false schedGetaffinityRow := fun i e u' h =>
  outRead_good false 2 1 _ i e u' h
theorem schedYieldRow_good : RowGood false schedYieldRow := identity_good false _
theorem schedGetPriorityMaxRow_good : RowGood false schedGetPriorityMaxRow := keepRow_good false _ _ _
theorem schedGetPriorityMinRow_good : RowGood false schedGetPriorityMinRow := keepRow_good false _ _ _

theorem clockGettimeRow_good : RowGood false clockGettimeRow := queryRow_good false _ _
theorem clockGetresRow_good : RowGood false clockGetresRow := queryRow_good false _ _
theorem unameRow_good : RowGood false unameRow := queryRow_good false _ _
theorem getrusageRow_good : RowGood false getrusageRow := queryRow_good false _ _
theorem getcpuRow_good : RowGood false getcpuRow := queryRow_good false _ _
theorem sysinfoRow_good : RowGood false sysinfoRow := queryRow_good false _ _
theorem getpidRow_good : RowGood false getpidRow := identity_good false _
theorem gettidRow_good : RowGood false gettidRow := identity_good false _

theorem rc_out_of_tame {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} (ht : Tame i.k e.k') :
    space.RegionsConfined i.k e ∧ (false = false → OutKept i.k e.k') ∧ OwnerKept i.k e.k' :=
  ⟨fun va _ => congrFun ht.1 va, fun _ => ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩,
    ⟨ht.2.2.2.2.1, ht.2.2.2.2.2⟩⟩

theorem prctlRow_good : RowGood false prctlRow := by
  rintro i e u' ⟨e', u'', hd, hf, -, hm⟩
  cases hd
  refine ⟨hf, ?_⟩
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · by_cases h1 : fdArg (i.args 0) = prSetDumpable
    · simp only [h1, ↓reduceIte] at hm
      exact rc_out_of_tame (by rw [hm.2.2.2.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    by_cases h2 : fdArg (i.args 0) = prSetNoNewPrivs
    · simp only [h2, ↓reduceIte] at hm
      exact rc_out_of_tame (by rw [hm.2.2.2.2.2.2.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    by_cases h3 : fdArg (i.args 0) = prSetThpDisable
    · simp only [h3, ↓reduceIte] at hm
      exact rc_out_of_tame (by rw [hm.2.2.2]; exact tame_refl _)
    by_cases h4 : fdArg (i.args 0) = prGetTaggedAddrCtrl
    · simp only [h4, ↓reduceIte] at hm
      exact rc_out_of_tame (by rw [hm.2.2]; exact tame_refl _)
    simp only [h1, h2, h3, h4, ↓reduceIte] at hm
    obtain ⟨hrc, fds, regions, stored, lazyFree, dumpable, filters, strict, startBrk, brk, pk, tg, hk⟩ := hm
    exact ⟨hrc, fun _ => by rw [hk]; exact ⟨rfl, rfl, rfl⟩, by rw [hk]; exact ⟨rfl, rfl⟩⟩
  · exact rc_out_of_tame (by rw [hm.2.1]; exact tame_refl _)

theorem seccompRow_good : RowGood false seccompRow := by
  rintro i e u' ⟨e', u'', hd, -, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · by_cases h1 : fdArg (i.args 0) = seccompSetModeFilter
    · simp only [h1, ↓reduceIte] at hm
      rcases hm with ⟨prog, fds, -, -, -, hk⟩ | ⟨-, hk⟩
      · exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · exact good_of_eq hf hk
    by_cases h2 : fdArg (i.args 0) = seccompSetModeStrict
    · simp only [h2, ↓reduceIte] at hm
      exact good_of_tame hf (by rw [hm.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · simp only [h1, h2, ↓reduceIte] at hm
      exact good_of_eq hf hm.1
  · exact good_of_eq hf hm.2

end TableLaws
end OSWitness.Linux
end
