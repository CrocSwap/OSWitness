/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Calls.TableLawsLift
public import OSWitness.Linux.Clone
public import OSWitness.Linux.LawsB5
/-!
# The Linux invariant laws (D1602; D2656 C4, Doug D2659 option 1)

`LinuxInv k` has one field, `nodup`: the thread ids of `k` are distinct. Launch has one thread.
Every completed row keeps the thread list, except `clone`/`clone3` with `CLONE_THREAD`, which add a
fresh id (`v ∉ i.k.threads`, Clone.lean). Signal, fault, sigreturn, save, park, ghost and residency
steps keep it. So all four laws hold. The row sweep below is a private copy of `TableLaws` /
`RowGoodSve`: the same proof scripts, with the thread list added to `Tame` and `OwnerKept`. It is
private because it is a proof auxiliary with no kernel claim. It lives here, downstream of `OS.lean`.

Not fields (D2659): a parked thread has saved registers, and an rseq registration belongs to a
listed thread. `InvEvent` quantifies over any `tid`, and no row checks that the caller is
listed. Also an open contract item (D2659), with no row change: `seccompRow` (Calls/Prctl.lean:138-142;
SET_MODE_FILTER without the no_new_privs/strict check, SET_MODE_STRICT with filters) is more
permissive than Linux. That is conservative, and the seal path takes mode and no_new_privs from X.
-/
@[expose] public noncomputable section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

namespace TableLawsT
open TableLaws (OutKept)

/-- `Tame` plus the thread list. -/
private def TameT (k k' : LinuxK) : Prop :=
  k'.regions = k.regions ∧ k'.written = k.written ∧ k'.stdoutObj = k.stdoutObj ∧
    k'.stderrObj = k.stderrObj ∧ k'.owner = k.owner ∧ k'.syncSet = k.syncSet ∧
    k'.threads = k.threads

/-- The registry kept, plus the thread list. -/
private def OwnerKeptT (k k' : LinuxK) : Prop :=
  k'.owner = k.owner ∧ k'.syncSet = k.syncSet ∧ k'.threads = k.threads

/-- `RowGood` with the thread list kept. -/
private def RowGoodT (out : Bool) (row : CallRow LinuxK Nat) : Prop :=
  ∀ i e u', row i (.done e u') →
    e.FramedSsbs i.user u' ∧ space.RegionsConfined i.k e ∧ (out = false → OutKept i.k e.k') ∧
      OwnerKeptT i.k e.k'

private theorem tameT_refl (k : LinuxK) : TameT k k := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem good_of_tame {out : Bool} {i : CallInput LinuxK Nat} {e : CallEffect LinuxK}
    {u' : UserSide} (hf : e.Framed i.user u') (ht : TameT i.k e.k') :
    e.FramedSsbs i.user u' ∧ space.RegionsConfined i.k e ∧ (out = false → OutKept i.k e.k') ∧
      OwnerKeptT i.k e.k' :=
  ⟨hf.2, fun va _ => congrFun ht.1 va, fun _ => ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩,
    ⟨ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2⟩⟩

private theorem good_of_eq {out : Bool} {i : CallInput LinuxK Nat} {e : CallEffect LinuxK}
    {u' : UserSide} (hf : e.Framed i.user u') (hk : e.k' = i.k) :
    e.FramedSsbs i.user u' ∧ space.RegionsConfined i.k e ∧ (out = false → OutKept i.k e.k') ∧
      OwnerKeptT i.k e.k' :=
  good_of_tame hf (by rw [hk]; exact tameT_refl _)

private theorem rc_out_of_tame {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} (ht : TameT i.k e.k') :
    space.RegionsConfined i.k e ∧ (false = false → OutKept i.k e.k') ∧ OwnerKeptT i.k e.k' :=
  ⟨fun va _ => congrFun ht.1 va, fun _ => ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1⟩,
    ⟨ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2⟩⟩

private theorem spaceEdit_good {out : Bool} {i : CallInput LinuxK Nat} {e : CallEffect LinuxK}
    {u' : UserSide} (hf : e.Framed i.user u') (hr : space.RegionsConfined i.k e)
    (hs : SpaceRowEdit i.k e.k') :
    e.FramedSsbs i.user u' ∧ space.RegionsConfined i.k e ∧ (out = false → OutKept i.k e.k') ∧
      OwnerKeptT i.k e.k' := by
  obtain ⟨R, S, L, T, B, hk⟩ := hs
  exact ⟨hf.2, hr, fun _ => by rw [hk]; exact ⟨rfl, rfl, rfl⟩, by rw [hk]; exact ⟨rfl, rfl, rfl⟩⟩

/-! ## Templates -/

private theorem keepRow_good (out : Bool) (o : (Fin 6 → BitVec 64) → List Buffer)
    (ok : CallInput LinuxK Nat → BitVec 64 → Prop) (errnos : List Nat) :
    RowGoodT out (keepRow o ok errnos) := by
  rintro i e u' ⟨e', u'', hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

private theorem queryRow_good (out : Bool) (o : (Fin 6 → BitVec 64) → List Buffer) (errnos : List Nat) :
    RowGoodT out (queryRow o errnos) := by
  rintro i e u' ⟨e', u'', hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

private theorem outRead_good (out : Bool) (buf len : Fin 6) (errnos : List Nat) :
    RowGoodT out (outRead buf len errnos) := by
  rintro i e u' ⟨e', u'', hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

private theorem opaqueKeep_good (out : Bool) (buf len : Fin 6) (errnos : List Nat) :
    RowGoodT out (opaqueKeep buf len errnos) := by
  rintro i e u' (h | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact outRead_good out buf len errnos i e u' h
  all_goals cases hd

private theorem identity_good (out : Bool) (value : LinuxK → Nat → BitVec 64) :
    RowGoodT out (identity value) := by
  rintro i e u' ⟨u'', hd, hr, hm, hmap⟩
  cases hd
  refine good_of_eq ⟨rfl, hr.symm, fun va _ => Or.inl (congrFun hm va), fun va _ => ?_⟩ rfl
  rcases hmap va (fun ⟨_, hb, _⟩ => nomatch hb) with ⟨h, -⟩ | ⟨a, b, ha, hb, hs⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨a, b, ha, hb, hs⟩)

/-- `fdCreate` whose install step is tame. -/
private theorem fdCreate_good (out : Bool) (o : Option Buffer)
    (install : CallInput LinuxK Nat → BitVec 64 → LinuxK → Prop)
    (hin : ∀ i fd k', install i fd k' → TameT i.k k') : RowGoodT out (fdCreate o install) := by
  rintro i e u' ⟨e', u'', hd, -, hf, hm⟩
  cases hd
  rcases hret : e.ret with fd | n <;> rw [hret] at hm
  · exact good_of_tame hf (hin i fd _ hm.1)
  · exact good_of_eq hf hm.1

private theorem setFd_tame (k : LinuxK) (j : Nat) (d : FileDesc) : TameT k (k.setFd j d) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dropFd_tame (k : LinuxK) (j : Nat) : TameT k (k.dropFd j) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Rows that may also block or restart: only the done case matters. -/
private theorem orBlockRestart_good (out : Bool) (row : CallRow LinuxK Nat) (h : RowGoodT out row) :
    RowGoodT out (fun i r => row i r ∨ (∃ key, r = .block key) ∨
      (∃ kind u', r = .restart kind [] u')) := by
  rintro i e u' (hr | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact h i e u' hr
  all_goals cases hd

private theorem RowGoodT.mono {row : CallRow LinuxK Nat} (b : Bool) (h : RowGoodT false row) : RowGoodT b row :=
  fun i e u' hr => let ⟨h1, h2, h3, h4⟩ := h i e u' hr; ⟨h1, h2, fun _ => h3 rfl, h4⟩

/-! ## B2 rows -/

/-- A signal that a completed call sends afterwards changes nothing that the laws speak about. -/
private theorem sigAfter_good {out : Bool} {row : CallRow LinuxK Nat} {R : CallInput LinuxK Nat → LinuxK → LinuxK → Prop}
    (hR : ∀ i k k', R i k k' → ∃ σ, k' = withSig k σ) (h : RowGoodT out row) : RowGoodT out (row.andThen R) := by
  rintro i e u' (⟨e₀, u₀, k', hr, hs, hd⟩ | ⟨hn, -⟩)
  · cases hd
    obtain ⟨σ, rfl⟩ := hR _ _ _ hs
    exact h i e₀ u' hr
  · exact absurd rfl (hn e u')

private theorem readRow_good : RowGoodT false readRow := by
  refine sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) ?_
  rintro i e u' (⟨h, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact outRead_good false 1 2 readErrnos i e u' h
  all_goals cases hd

/-- `write` is an output call: framed, regions kept. -/
private theorem writeRow_good : RowGoodT true writeRow := by
  rintro i e u' (⟨e', u'', hd, -, hme, hf, hm⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · cases hd
    have h3 : e.k'.regions = i.k.regions ∧ e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet ∧ e.k'.threads = i.k.threads := by
      rcases hret : e.ret with n | errno <;> rw [hret] at hm
      · obtain ⟨d, -, -, -, -, hrest⟩ := hm
        split at hrest
        · rw [hrest.2]; exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨_, _, _, _, _, rfl, h₁, h₂⟩ := hrest
          obtain ⟨σ, hk⟩ := sent_sig (h₁.elim Or.inl And.right) h₂
          rw [hk]; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨w, σ, hk⟩ := hm.2.kept; rw [hk]; exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨hf.2, fun va _ => congrFun h3.1 va, ?_, h3.2⟩
    intro h; cases h
  all_goals cases hd

private theorem writevRow_good : RowGoodT true writevRow := by
  rintro i e u' (⟨e', u'', hd, -, hme, hf, hm⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · cases hd
    have h3 : e.k'.regions = i.k.regions ∧ e.k'.owner = i.k.owner ∧ e.k'.syncSet = i.k.syncSet ∧ e.k'.threads = i.k.threads := by
      rcases hret : e.ret with n | errno <;> rw [hret] at hm
      · obtain ⟨d, -, -, hrest⟩ := hm
        split at hrest
        · rw [hrest]; exact ⟨rfl, rfl, rfl, rfl⟩
        · obtain ⟨_, _, _, _, rfl, h₁, h₂⟩ := hrest
          obtain ⟨σ, hk⟩ := sent_sig h₁ h₂
          rw [hk]; exact ⟨rfl, rfl, rfl, rfl⟩
      · obtain ⟨w, σ, hk⟩ := hm.2.kept; rw [hk]; exact ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨hf.2, fun va _ => congrFun h3.1 va, ?_, h3.2⟩
    intro h; cases h
  all_goals cases hd

private theorem openatRow_good : RowGoodT false openatRow := by
  refine sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) ?_
  rintro i e u' (⟨h, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact fdCreate_good false none openatInstall
      (fun i fd k' ⟨_, _, d, _, _, hk⟩ => hk ▸ setFd_tame _ _ _) i e u' h
  all_goals cases hd

private theorem closeRow_good : RowGoodT false closeRow := by
  refine sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) ?_
  rintro i e u' ⟨e', u'', hd, -, -, hf, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · exact good_of_tame hf (hm.2.2 ▸ dropFd_tame _ _)
  · rcases hm with ⟨-, -, hk⟩ | ⟨-, -, hk⟩
    · exact good_of_eq hf hk
    · exact good_of_tame hf (hk ▸ dropFd_tame _ _)

private theorem fstatRow_good : RowGoodT false fstatRow := by
  unfold fstatRow statRow; exact keepRow_good false _ _ _
private theorem newfstatatRow_good : RowGoodT false newfstatatRow := orBlockRestart_good false _ (keepRow_good false _ _ _)

private theorem clockNanosleepRow_good : RowGoodT false clockNanosleepRow := by
  rintro i e u' (⟨e', u'', hd, hk, -, hf, -⟩ | ⟨_, _, _, hd, -⟩)
  · cases hd; exact good_of_eq hf hk
  · cases hd

private theorem limitSet_good {out : Bool} {res : Nat} {i : CallInput LinuxK Nat} {e : CallEffect LinuxK} {u' : UserSide}
    (hf : e.Framed i.user u') (h : LimitSet res i.k e u') :
    e.FramedSsbs i.user u' ∧ space.RegionsConfined i.k e ∧ (out = false → OutKept i.k e.k') ∧ OwnerKeptT i.k e.k' := by
  obtain ⟨lim, ⟨-, hk⟩ | ⟨-, b, hb, -, -, -, -, p, -, rg, st, sr, hk, hall⟩⟩ := h
  · exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · refine ⟨hf.2, fun va out => ?_, fun _ => by rw [hk]; exact ⟨rfl, rfl, rfl⟩, by rw [hk]; exact ⟨rfl, rfl, rfl⟩⟩
    show e.k'.regions va = i.k.regions va
    rw [hb] at out
    rw [hk]
    exact ((hall va).1 fun ⟨w, hw, ha⟩ => out ⟨w, ⟨b, List.mem_singleton.mpr rfl, hw⟩, ha⟩).1

private theorem prlimit64Row_good : RowGoodT false prlimit64Row := by
  rintro i e u' ⟨e', u'', hd, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · rcases hm.2.2 with hk | ⟨-, h⟩
    · exact good_of_eq hf hk.2
    · exact limitSet_good hf h
  · rcases hm.2 with hk | ⟨-, -, -, h⟩
    · exact good_of_eq hf hk.2
    · exact limitSet_good hf h

private theorem setrlimitRow_good : RowGoodT false setrlimitRow := by
  rintro i e u' ⟨e', u'', hd, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · exact limitSet_good hf hm.2
  · exact good_of_eq hf hm.2.2

private theorem getrandomRow_good : RowGoodT false getrandomRow := by
  rintro i e u' (h | ⟨_, hd⟩ | ⟨_, _, hd⟩)
  · exact outRead_good false 0 1 _ i e u' h
  all_goals cases hd

private theorem anonInstall_tame : ∀ i fd k', anonInstall i fd k' → TameT i.k k' :=
  fun _ _ _ ⟨_, _, _, hk⟩ => hk ▸ setFd_tame _ _ _

private theorem dupRow_good : RowGoodT false dupRow := fun i e u' h =>
  fdCreate_good false none dupInstall (fun _ _ _ ⟨_, _, _, hk⟩ => hk ▸ setFd_tame _ _ _) i e u' h.1
private theorem eventfd2Row_good : RowGoodT false eventfd2Row := fun i e u' h =>
  fdCreate_good false none anonInstall anonInstall_tame i e u' h.1
private theorem epollCreate1Row_good : RowGoodT false epollCreate1Row := fun i e u' h =>
  fdCreate_good false none anonInstall anonInstall_tame i e u' h.1

private theorem pipe2Row_good : RowGoodT false pipe2Row := by
  rintro i e u' ⟨e', u'', hd, -, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · obtain ⟨-, -, rd, wr, o, -, -, -, hk⟩ := hm
    exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact good_of_eq hf hm.2

private theorem fcntlRow_good : RowGoodT false fcntlRow := by
  intro i e u' h
  unfold fcntlRow at h
  split at h
  · exact fdCreate_good false none _ (fun _ _ _ ⟨_, _, _, hk⟩ => hk ▸ setFd_tame _ _ _) i e u' h.1
  · rcases h with ⟨e', u'', hd, hk, -, hf, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩
    · cases hd; exact good_of_eq hf hk
    all_goals cases hd

private theorem unmodelledRow_good (o : Bool) : RowGoodT o (unmodelledRow o) := by
  rintro i e u' (⟨e', u'', hd, hf, hrc, fds, w, rg, st, lz, ds, du, mi, sh, hk, -, hw⟩ | ⟨_, hd⟩ | ⟨_, _, _, hd⟩)
  · cases hd
    refine ⟨hf.2, hrc, fun ho => ?_, by rw [hk]; exact ⟨rfl, rfl, rfl⟩⟩
    rw [hk]
    exact ⟨hw ho, rfl, rfl⟩
  all_goals cases hd

private theorem uncoveredRow_good (c : UnmodelledCall) : RowGoodT c.output (uncoveredRow c) :=
  fun i e u' h => unmodelledRow_good c.output i e u' (uncoveredRow_done h)

/-- A change after the call that keeps what the laws speak about. -/
private theorem after_good {out : Bool} {row : CallRow LinuxK Nat} {R : CallInput LinuxK Nat → LinuxK → LinuxK → Prop}
    (hR : ∀ i k k', R i k k' → TameT k k') (h : RowGoodT out row) : RowGoodT out (row.andThen R) := by
  rintro i e u' (⟨e₀, u₀, k', hr, hs, hd⟩ | ⟨hn, -⟩)
  · cases hd
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h i e₀ u' hr
    obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇⟩ := hR _ _ _ hs
    refine ⟨h₁, fun va hv => (congrFun t₁ va).trans (h₂ va hv), fun ho => ?_, t₅.trans h₄.1, t₆.trans h₄.2.1, t₇.trans h₄.2.2⟩
    obtain ⟨o₁, o₂, o₃⟩ := h₃ ho
    exact ⟨t₂.trans o₁, t₃.trans o₂, t₄.trans o₃⟩
  · exact absurd rfl (hn e u')

private theorem withSig_tameT (k : LinuxK) (σ : SigState) : TameT k (withSig k σ) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem unlockRow_good : RowGoodT false unlockRow :=
  after_good (by rintro i k _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (unmodelledRow_good false)

private theorem timerChangeRow_good : RowGoodT false timerChangeRow :=
  after_good (by rintro i k _ ⟨_, _, rfl⟩; exact withSig_tameT _ _) (unmodelledRow_good false)

private theorem sigtimedwaitRow_good : RowGoodT false sigtimedwaitRow :=
  after_good (by rintro i k _ ⟨_, _, rfl⟩; exact withSig_tameT _ _) (unmodelledRow_good false)

private theorem sigqueueRow_good : RowGoodT false sigqueueRow := by
  refine after_good ?_ (unmodelledRow_good false)
  rintro i k _ (rfl | ⟨_, _, _, _, _, _, rfl⟩ | (rfl | rfl) | ⟨_, rfl | rfl⟩)
  all_goals first | exact tameT_refl _ | exact withSig_tameT _ _

private theorem idsChange_tame {k k' : LinuxK} {tid : Nat} {R : Ids → Ids → Prop} (h : IdsChange k tid R k') : TameT k k' := by
  obtain ⟨_, _, rfl, -⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem setIdsRow_good (R : CallInput LinuxK Nat → Ids → Ids → Prop) : RowGoodT false (setIdsRow R) := by
  rintro i e u' ⟨e', u'', hd, -, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · exact good_of_tame hf (idsChange_tame hm.2)
  · exact good_of_eq hf hm.2

private theorem setFsRow_good (get : Ids → BitVec 32) (R : CallInput LinuxK Nat → Ids → Ids → Prop) :
    RowGoodT false (setFsRow get R) := by
  rintro i e u' ⟨e', u'', v, hd, -, hf, -, -, -, h⟩
  cases hd; exact good_of_tame hf (idsChange_tame h)

private theorem getIdRow_good (get : Ids → BitVec 32) : RowGoodT false (getIdRow get) := by
  rintro i e u' ⟨e', u'', v, hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

private theorem getThreeRow_good (get : Ids → IdSet) : RowGoodT false (getThreeRow get) := by
  rintro i e u' ⟨e', u'', hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

private theorem getgroupsRow_good : RowGoodT false getgroupsRow := by
  rintro i e u' ⟨e', u'', hd, hk, -, hf, -⟩
  cases hd; exact good_of_eq hf hk

private theorem namespaceRow_good : RowGoodT false namespaceRow :=
  after_good (by rintro i k _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (unmodelledRow_good false)

private theorem execveRow_good : RowGoodT false execveRow := by
  refine sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) ?_
  rintro i e u' (⟨_, _, _, hd, -⟩ | ⟨e', u'', hd, hk, -, hf, -⟩ | ⟨_, hd⟩ | ⟨_, _, hd⟩ | hd)
  · cases hd
  · cases hd; exact good_of_eq hf hk
  all_goals cases hd

private theorem idRowList_good : ∀ p ∈ idRowList, RowGoodT false p.2 := by
  simp only [idRowList, List.forall_mem_cons]
  exact ⟨setIdsRow_good _, setIdsRow_good _, setIdsRow_good _, setIdsRow_good _, setIdsRow_good _,
    getThreeRow_good _, setIdsRow_good _, getThreeRow_good _, setFsRow_good _ _, setFsRow_good _ _, getgroupsRow_good,
    setIdsRow_good _, getIdRow_good _, getIdRow_good _, getIdRow_good _, getIdRow_good _, namespaceRow_good,
    fun _ h => nomatch h⟩

private theorem ioctlRow_good : RowGoodT true ioctlRow :=
  sigAfter_good (fun _ _ _ ⟨_, _, h⟩ => ⟨_, h⟩) (unmodelledRow_good true)

private theorem lseekRow_good : RowGoodT false lseekRow := orBlockRestart_good false _ (keepRow_good false _ _ _)
private theorem faccessatRow_good : RowGoodT false faccessatRow := orBlockRestart_good false _ (keepRow_good false _ _ _)
private theorem epollCtlRow_good : RowGoodT false epollCtlRow := keepRow_good false _ _ _
private theorem shutdownRow_good : RowGoodT false shutdownRow :=
  sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) (keepRow_good false _ _ _)
private theorem mlockallRow_good : RowGoodT false mlockallRow := by
  rintro i e u' ⟨e', u'', hd, -, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · exact good_of_tame hf (by rw [hm.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exact good_of_tame hf (by rw [hm.2]; exact tameT_refl _)
private theorem getdents64Row_good : RowGoodT false getdents64Row :=
  sigAfter_good (fun _ _ _ h => sent_sig (n := 0) (Or.inl rfl) h) (opaqueKeep_good false _ _ _)
private theorem readlinkatRow_good : RowGoodT false readlinkatRow := opaqueKeep_good false _ _ _
private theorem getcwdRow_good : RowGoodT false getcwdRow := opaqueKeep_good false _ _ _

private theorem epollPwaitRow_good : RowGoodT false epollPwaitRow := by
  intro i e u' h
  unfold epollPwaitRow at h
  rcases h with ⟨e', u'', hd, hk, -, hf, -⟩ | h
  · cases hd; exact good_of_eq hf hk
  · rcases h with ⟨_, hd⟩ | ⟨_, _, hd⟩ <;> cases hd

private theorem schedSetschedulerRow_good : RowGoodT false schedSetschedulerRow := keepRow_good false _ _ _
private theorem schedGetschedulerRow_good : RowGoodT false schedGetschedulerRow := keepRow_good false _ _ _
private theorem schedGetparamRow_good : RowGoodT false schedGetparamRow := keepRow_good false _ _ _
private theorem schedSetaffinityRow_good : RowGoodT false schedSetaffinityRow := keepRow_good false _ _ _
private theorem schedGetaffinityRow_good : RowGoodT false schedGetaffinityRow := fun i e u' h =>
  outRead_good false 2 1 _ i e u' h
private theorem schedYieldRow_good : RowGoodT false schedYieldRow := identity_good false _
private theorem schedGetPriorityMaxRow_good : RowGoodT false schedGetPriorityMaxRow := keepRow_good false _ _ _
private theorem schedGetPriorityMinRow_good : RowGoodT false schedGetPriorityMinRow := keepRow_good false _ _ _

private theorem clockGettimeRow_good : RowGoodT false clockGettimeRow := queryRow_good false _ _
private theorem clockGetresRow_good : RowGoodT false clockGetresRow := queryRow_good false _ _
private theorem unameRow_good : RowGoodT false unameRow := queryRow_good false _ _
private theorem getrusageRow_good : RowGoodT false getrusageRow := queryRow_good false _ _
private theorem getcpuRow_good : RowGoodT false getcpuRow := queryRow_good false _ _
private theorem sysinfoRow_good : RowGoodT false sysinfoRow := queryRow_good false _ _
private theorem getpidRow_good : RowGoodT false getpidRow := identity_good false _
private theorem gettidRow_good : RowGoodT false gettidRow := identity_good false _

private theorem prctlRow_good : RowGoodT false prctlRow := by
  rintro i e u' ⟨e', u'', hd, hf, -, hm⟩
  cases hd
  refine ⟨hf, ?_⟩
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · by_cases h1 : fdArg (i.args 0) = prSetDumpable
    · simp only [h1, ↓reduceIte] at hm
      exact rc_out_of_tame (by rw [hm.2.2.2.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    by_cases h2 : fdArg (i.args 0) = prSetNoNewPrivs
    · simp only [h2, ↓reduceIte] at hm
      exact rc_out_of_tame (by rw [hm.2.2.2.2.2.2.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    by_cases h3 : fdArg (i.args 0) = prSetThpDisable
    · simp only [h3, ↓reduceIte] at hm
      exact rc_out_of_tame (by rw [hm.2.2.2]; exact tameT_refl _)
    by_cases h4 : fdArg (i.args 0) = prGetTaggedAddrCtrl
    · simp only [h4, ↓reduceIte] at hm
      exact rc_out_of_tame (by rw [hm.2.2]; exact tameT_refl _)
    simp only [h1, h2, h3, h4, ↓reduceIte] at hm
    obtain ⟨hrc, fds, regions, stored, lazyFree, dumpable, filters, strict, startBrk, brk, pk, tg, hk⟩ := hm
    exact ⟨hrc, fun _ => by rw [hk]; exact ⟨rfl, rfl, rfl⟩, by rw [hk]; exact ⟨rfl, rfl, rfl⟩⟩
  · exact rc_out_of_tame (by rw [hm.2.1]; exact tameT_refl _)

private theorem seccompRow_good : RowGoodT false seccompRow := by
  rintro i e u' ⟨e', u'', hd, -, hf, -, hm⟩
  cases hd
  rcases hret : e.ret with v | n <;> rw [hret] at hm
  · by_cases h1 : fdArg (i.args 0) = seccompSetModeFilter
    · simp only [h1, ↓reduceIte] at hm
      rcases hm with ⟨prog, fds, -, -, -, hk⟩ | ⟨-, hk⟩
      · exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · exact good_of_eq hf hk
    by_cases h2 : fdArg (i.args 0) = seccompSetModeStrict
    · simp only [h2, ↓reduceIte] at hm
      exact good_of_tame hf (by rw [hm.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    · simp only [h1, h2, ↓reduceIte] at hm
      exact good_of_eq hf hm.1
  · exact good_of_eq hf hm.2


/-! ## B1: the space rows -/

private theorem mmapRow_good : RowGoodT false mmapRow := fun _ _ _ h =>
  spaceEdit_good (mmapRow_framed h) (mmapRow_regionsConfined h) (mmapRow_spaceEdit h)
private theorem munmapRow_good : RowGoodT false munmapRow := fun _ _ _ h =>
  spaceEdit_good (munmapRow_framed h) (munmapRow_regionsConfined h) (munmapRow_spaceEdit h)
private theorem mprotectRow_good : RowGoodT false mprotectRow := fun _ _ _ h =>
  spaceEdit_good (mprotectRow_framed h) (mprotectRow_regionsConfined h) (mprotectRow_spaceEdit h)
private theorem brkRow_good : RowGoodT false brkRow := fun _ _ _ h =>
  spaceEdit_good (brkRow_framed h) (brkRow_regionsConfined h) (brkRow_spaceEdit h)
private theorem madviseRow_good : RowGoodT false madviseRow := fun _ _ _ h =>
  spaceEdit_good (madviseRow_framed h) (madviseRow_regionsConfined h) (madviseRow_spaceEdit h)
private theorem mremapRow_good : RowGoodT false mremapRow := fun _ _ _ h =>
  spaceEdit_good (mremapRow_framed h) (mremapRow_regionsConfined h) (mremapRow_spaceEdit h)

/-! ## B5: the lifecycle rows -/

private theorem exitRow_good : RowGoodT false exitRow := fun _ _ _ h => nomatch h

private theorem exitGroupRow_good : RowGoodT false exitGroupRow := fun _ _ _ h => nomatch h

private theorem setTidAddressRow_good : RowGoodT false setTidAddressRow := by
  rintro i e u' ⟨u'', h, hf⟩
  cases h; exact good_of_tame hf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem setRobustListRow_good : RowGoodT false setRobustListRow := by
  rintro i e u' ⟨u'', ⟨-, h, hf⟩ | ⟨-, h, hf⟩⟩ <;> cases h <;>
    exact good_of_tame hf ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem waitShape_good (outs errOuts : List Buffer) :
    RowGoodT false (fun i r => WaitShape i outs errOuts r) := by
  rintro i e u' (⟨-, h | ⟨_, _, h, -⟩⟩ | ⟨e', u'', h, hf, -, -, ch, hk, -⟩)
  · cases h
  · cases h
  · cases h; exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem wait4Row_good : RowGoodT false wait4Row := fun i e u' h => waitShape_good _ _ i e u' h

private theorem waitidRow_good : RowGoodT false waitidRow := fun i e u' h => waitShape_good _ _ i e u' h

private theorem futexRow_good : RowGoodT false futexRow := by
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
        cases hd; exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      · rcases h with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨e', u'', hd, -, hf, -, W, hk⟩
        · cases h
        · cases h
        · cases hd; exact good_of_tame hf (by rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem rseqRow_good : RowGoodT false rseqRow := by
  intro i e u' h
  obtain ⟨e', u'', hd, hf, -, -, hm⟩ := h
  cases hd
  refine good_of_tame hf ?_
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok v =>
    obtain ⟨-, reg, hk, -⟩ := hm
    rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | err n =>
    obtain ⟨-, hseg, hk, -⟩ := hm
    by_cases hc : n = EFAULT ∧ (i.args 2).getLsbD 0 = true
    · obtain ⟨ss, hss, -⟩ := hseg hc
      rw [hss]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [hk hc]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## B4: the signal rows -/

private theorem sigactionRow_good : RowGoodT false sigactionRow := by
  rintro i e u' ⟨e', u'', hd, -, hf, h⟩
  cases hd
  refine good_of_tame hf ?_
  rcases h with ⟨-, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ |
    ⟨-, -, -, -, ⟨-, hk⟩ | ⟨_, _, _, _, -, -, -, -, hk⟩, -⟩ <;> rw [hk]
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | (unfold installAction; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem sigprocmaskRow_good : RowGoodT false sigprocmaskRow := by
  rintro i e u' ⟨e', u'', hd, -, hf, h⟩
  cases hd
  refine good_of_tame hf ?_
  rcases h with ⟨-, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ | ⟨-, -, -, -, -, hk⟩ |
    ⟨-, ⟨-, hk⟩ | ⟨_, _, -, -, hk⟩, -⟩ <;> rw [hk] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sigaltstackRow_good : RowGoodT false sigaltstackRow := by
  rintro i e u' ⟨e', u'', hd, -, hf, h⟩
  cases hd
  refine good_of_tame hf ?_
  rcases h with ⟨-, -, -, -, hk⟩ | ⟨-, -, _, _, _, _, -, -, -, -, -, -, hk⟩ | ⟨_, -, hk, -⟩ <;>
    rw [hk] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem killRow_good : RowGoodT false killRow := by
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
    · rw [hk]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases hk with (hk | hk) | (hk | hk) <;> rw [hk] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | err n => rw [hm.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem threadKill_good (tgid : Option Int) (tid sigArg : BitVec 64) :
    RowGoodT false (fun i r => threadKill i tgid tid sigArg r) := by
  intro i e u' h
  obtain ⟨e', u'', hd, hf, -, -, hm⟩ := h
  cases hd
  refine good_of_tame hf ?_
  generalize hret : e.ret = ret at hm
  cases ret with
  | ok v =>
    obtain ⟨-, -, -, hm⟩ := hm
    split at hm
    · rw [hm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rcases hm with (hk | hk) | (hk | hk) <;> rw [hk] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | err n => rw [hm.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem tkillRow_good : RowGoodT false tkillRow := fun i e u' h => threadKill_good _ _ _ i e u' h

private theorem tgkillRow_good : RowGoodT false tgkillRow := by
  rintro i e u' (⟨-, h⟩ | ⟨e', u'', hd, hf, -, -, hk, -⟩)
  · exact threadKill_good _ _ _ i e u' h
  · cases hd; exact good_of_eq hf hk

end TableLawsT

namespace InvRows
open TableLawsT

/-- A step keeps the thread ids distinct. -/
private def Keeps (k l : LinuxK) : Prop := k.threads.Nodup → l.threads.Nodup

private theorem Keeps.refl (k : LinuxK) : Keeps k k := id

private theorem Keeps.trans {k l m : LinuxK} (h : Keeps k l) (g : Keeps l m) : Keeps k m :=
  fun n => g (h n)

private theorem Keeps.of_eq {k l : LinuxK} (h : l.threads = k.threads) : Keeps k l :=
  fun n => h ▸ n

/-- Every completed result of `row` keeps the thread ids distinct. -/
private def RowKeeps (row : CallRow LinuxK Nat) : Prop :=
  ∀ i e u', row i (.done e u') → Keeps i.k e.k'

private theorem rowKeeps_of_goodT {out : Bool} {row : CallRow LinuxK Nat} (h : RowGoodT out row) :
    RowKeeps row :=
  fun i e u' hr => Keeps.of_eq (h i e u' hr).2.2.2.2.2

private theorem cloneEffect_keeps (flags : BitVec 64) (pw : List Buffer) (sp tls ctid : BitVec 64) :
    RowKeeps (fun i r => cloneEffect i flags pw sp tls ctid r) := by
  rintro i e u' (⟨_, h⟩ | ⟨e', u'', h, -, -, hm⟩)
  · cases h
  · cases h
    intro hn
    generalize hret : e.ret = ret at hm
    cases ret with
    | ok v =>
      obtain ⟨-, hv, -, fds, -, hth, hpr⟩ := hm
      cases hfl : flags.getLsbD 16
      · obtain ⟨ch, hk, -⟩ := hpr hfl
        rw [hk]; exact hn
      · rw [hth hfl]
        exact (List.nodup_cons.mpr ⟨hv, hn⟩ : (v.toNat :: i.k.threads).Nodup)
    | err n =>
      obtain ⟨-, -, hk⟩ := hm
      rw [hk]; exact hn

private theorem cloneRow_keeps : RowKeeps cloneRow :=
  fun i e u' h => cloneEffect_keeps _ _ _ _ _ i e u' h

private theorem clone3Row_keeps : RowKeeps clone3Row := by
  rintro i e u' (⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, h⟩ | ⟨e', u'', h, -, -, -, hk, -⟩)
  · exact cloneEffect_keeps _ _ _ _ _ i e u' h
  · cases h; exact Keeps.of_eq (by rw [hk])

private theorem linuxRowList_keeps : ∀ p ∈ linuxRowList, RowKeeps p.2 := by
  rw [linuxRowList, List.forall_mem_append, List.forall_mem_append]
  refine ⟨⟨?_, fun p hp => rowKeeps_of_goodT (idRowList_good p hp)⟩, List.forall_mem_singleton.mpr (rowKeeps_of_goodT execveRow_good)⟩
  simp only [afterRowList, List.cons_append, List.nil_append, List.forall_mem_cons]
  refine ⟨rowKeeps_of_goodT readRow_good, rowKeeps_of_goodT writeRow_good,
    rowKeeps_of_goodT openatRow_good, rowKeeps_of_goodT closeRow_good,
    rowKeeps_of_goodT fstatRow_good, rowKeeps_of_goodT newfstatatRow_good,
    rowKeeps_of_goodT clockGettimeRow_good, rowKeeps_of_goodT clockGetresRow_good,
    rowKeeps_of_goodT clockNanosleepRow_good, rowKeeps_of_goodT unameRow_good,
    rowKeeps_of_goodT getrusageRow_good, rowKeeps_of_goodT getcpuRow_good,
    rowKeeps_of_goodT getpidRow_good, rowKeeps_of_goodT gettidRow_good,
    rowKeeps_of_goodT sysinfoRow_good, rowKeeps_of_goodT prlimit64Row_good,
    rowKeeps_of_goodT getrandomRow_good, rowKeeps_of_goodT dupRow_good,
    rowKeeps_of_goodT eventfd2Row_good, rowKeeps_of_goodT epollCreate1Row_good,
    rowKeeps_of_goodT pipe2Row_good, rowKeeps_of_goodT fcntlRow_good,
    rowKeeps_of_goodT ioctlRow_good, rowKeeps_of_goodT lseekRow_good,
    rowKeeps_of_goodT getdents64Row_good, rowKeeps_of_goodT readlinkatRow_good,
    rowKeeps_of_goodT getcwdRow_good, rowKeeps_of_goodT faccessatRow_good,
    rowKeeps_of_goodT epollCtlRow_good, rowKeeps_of_goodT epollPwaitRow_good,
    rowKeeps_of_goodT shutdownRow_good, rowKeeps_of_goodT mlockallRow_good,
    rowKeeps_of_goodT writevRow_good, rowKeeps_of_goodT schedSetschedulerRow_good,
    rowKeeps_of_goodT schedGetschedulerRow_good, rowKeeps_of_goodT schedGetparamRow_good,
    rowKeeps_of_goodT schedSetaffinityRow_good, rowKeeps_of_goodT schedGetaffinityRow_good,
    rowKeeps_of_goodT schedYieldRow_good, rowKeeps_of_goodT schedGetPriorityMaxRow_good,
    rowKeeps_of_goodT schedGetPriorityMinRow_good, rowKeeps_of_goodT prctlRow_good,
    rowKeeps_of_goodT seccompRow_good, rowKeeps_of_goodT mmapRow_good,
    rowKeeps_of_goodT munmapRow_good, rowKeeps_of_goodT mprotectRow_good,
    rowKeeps_of_goodT brkRow_good, rowKeeps_of_goodT madviseRow_good,
    rowKeeps_of_goodT mremapRow_good, rowKeeps_of_goodT sigactionRow_good,
    rowKeeps_of_goodT sigprocmaskRow_good, rowKeeps_of_goodT sigaltstackRow_good,
    rowKeeps_of_goodT killRow_good, rowKeeps_of_goodT tkillRow_good,
    rowKeeps_of_goodT tgkillRow_good, rowKeeps_of_goodT exitRow_good,
    rowKeeps_of_goodT exitGroupRow_good, rowKeeps_of_goodT setTidAddressRow_good,
    rowKeeps_of_goodT setRobustListRow_good, rowKeeps_of_goodT wait4Row_good,
    rowKeeps_of_goodT waitidRow_good, cloneRow_keeps, clone3Row_keeps,
    rowKeeps_of_goodT futexRow_good, rowKeeps_of_goodT rseqRow_good,
    rowKeeps_of_goodT (unmodelledRow_good false),
    rowKeeps_of_goodT timerChangeRow_good, rowKeeps_of_goodT timerChangeRow_good,
    rowKeeps_of_goodT sigtimedwaitRow_good, rowKeeps_of_goodT sigqueueRow_good,
    rowKeeps_of_goodT unlockRow_good, rowKeeps_of_goodT unlockRow_good, rowKeeps_of_goodT unlockRow_good,
    rowKeeps_of_goodT setrlimitRow_good, fun _ h => nomatch h⟩

/-- Every row `linuxRow` returns keeps the thread ids distinct. -/
private theorem linuxRow_keeps (n : Nat) (row : CallRow LinuxK Nat) (h : linuxRow n = some row) :
    RowKeeps row := by
  unfold linuxRow at h
  split at h
  · rename_i row' hlk
    cases h
    exact linuxRowList_keeps _ (TableLaws.lookup_mem _ _ _ hlk)
  · split at h
    · rename_i c _
      cases h
      exact rowKeeps_of_goodT (unmodelledRow_good c.output)
    · obtain ⟨c, -, hrow⟩ := Option.map_eq_some_iff.mp h
      subst hrow
      exact rowKeeps_of_goodT (uncoveredRow_good c)

/-! ## Composition over an event (as `V1ProcessFrame.event_frame`, with no policy) -/

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {k l : LinuxK} {u : UserSide} {tid : Nat} {o : EventOutcome LinuxK Nat}

private def Continues (k : LinuxK) : EventOutcome LinuxK Nat → Prop
  | .resume _ _ l | .block l => Keeps k l
  | .terminal _ => True

private theorem through (h : Keeps k l) (g : Continues l o) : Continues k o := by
  cases o with
  | terminal => trivial
  | _ => exact h.trans g

private theorem signalOnly (h : SigOnly k l) : Keeps k l := by
  obtain ⟨_, rfl⟩ := h
  exact Keeps.refl k

private theorem delivery {sig : Signal} {forced : Bool}
    (h : (linuxOS vvar vdso fa).DeliverCore u k tid sig forced o) : Continues k o := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, t, l, hd, _, rfl⟩
  · trivial
  · trivial
  · change Keeps k l
    apply signalOnly
    simp only [linuxOS, linuxSignals, deliverWith] at hd
    split at hd
    · exact hd.2.1
    · simp only [HandlerEntry] at hd
      repeat (first | exact hd.1 | exact hd | obtain ⟨_, hd⟩ := hd)

private theorem deliverOne {sig : Signal} {forced : Bool}
    (h : (linuxOS vvar vdso fa).DeliverOne u k tid sig forced o) : Continues k o := by
  rcases h with ⟨_, l, _, hq, _, hc⟩ | ⟨_, hc⟩
  · simp only [linuxOS, linuxSignals, dequeueWith] at hq
    exact through (signalOnly hq.1) (delivery hc)
  · exact delivery hc

private theorem deliver {sig : Signal} {forced : Bool}
    (h : (linuxOS vvar vdso fa).Deliver u k tid sig forced o) : Continues k o := by
  refine h.fold (R := fun _ k _ _ _ o => Continues k o) deliverOne ?_
  intro _ k _ _ _ _ k₁ _ _ h _ ih
  exact through (show Keeps k k₁ from deliverOne h) ih

private theorem returnAs (h : (linuxOS vvar vdso fa).ReturnAs u k tid o) : Continues k o := by
  rcases h with ⟨_, t, _, _, rfl⟩ | ⟨_, _, hd⟩
  · exact Keeps.refl k
  · exact deliver hd

private theorem switchFrom (h : (linuxOS vvar vdso fa).SwitchFrom u k tid o) : Continues k o := by
  rcases h with rfl | ⟨_, _, _, _, _, hr⟩
  · exact Keeps.refl k
  · exact through (l := (linuxOS vvar vdso fa).threads.save k tid u.regs)
      (Keeps.refl k) (returnAs hr)

private theorem toUser (h : (linuxOS vvar vdso fa).ReturnToUser u k tid o) : Continues k o := by
  rcases h with h | h
  · exact returnAs h
  · exact switchFrom h

private theorem silent {v : UserSide}
    (hs : (linuxOS vvar vdso fa).faults.silent u k tid v l)
    (hr : (linuxOS vvar vdso fa).ReturnToUser v l tid o) : Continues k o := by
  refine through ?_ (toUser hr)
  obtain ⟨_, ⟨_, _, hK⟩, _⟩ := hs
  rcases silentK_sig hK with rfl | ⟨_, rfl⟩ <;> exact Keeps.refl k

private theorem fault {ent : Entry}
    (h : (linuxOS vvar vdso fa).FaultEvent ent u k tid o) : Continues k o := by
  obtain ⟨cls, _, h⟩ := h
  cases cls with
  | resolved =>
    obtain ⟨l, _, ⟨_, _, _, _, _, rfl⟩, _, _, _, hr⟩ := h
    refine through ?_ (toUser hr)
    exact Keeps.refl k
  | emulated =>
    obtain ⟨_, _, hr⟩ := h
    exact toUser hr
  | unresolved => exact deliver h
  | silent =>
    obtain ⟨_, _, hs, hr⟩ := h
    exact silent hs hr

private theorem asyncEvent {ent : Entry}
    (h : (linuxOS vvar vdso fa).AsyncEvent ent u k tid o) : Continues k o := by
  obtain ⟨cls, _, h⟩ := h
  cases cls with
  | resolved | emulated => exact h.elim
  | unresolved => exact deliver h
  | silent =>
    obtain ⟨_, _, hs, hr⟩ := h
    exact silent hs hr

private theorem call {r : CallResult LinuxK}
    (keep : ∀ e v, r = .done e v → Keeps k e.k')
    (h : (linuxOS vvar vdso fa).CallOutcome u k tid r o) : Continues k o := by
  cases r with
  | done e v =>
    obtain ⟨_, _, _, hr⟩ := h
    exact through (keep e v rfl) (toUser hr)
  | block key =>
    refine through ?_ (switchFrom h)
    exact Keeps.refl k
  | restart =>
    rcases h with ⟨_, _, _, _, ⟨_, hr⟩ | ⟨_, _, hd⟩ | ⟨_, _, _, rfl⟩⟩
    · exact toUser hr
    · exact deliver hd
    · trivial
  | terminal =>
    subst o
    trivial

private theorem sigreturn {v : UserSide} (h : (linuxOS vvar vdso fa).signals.sigreturn u k tid v l) :
    Keeps k l := by
  simp only [linuxOS, linuxSignals, sigreturnWith] at h
  have hs : SigOnly k l := by
    repeat (first | exact h.1 | exact h | obtain ⟨_, h⟩ := h)
  exact signalOnly hs

private theorem svc (h : (linuxOS vvar vdso fa).SvcEvent u k tid o) : Continues k o := by
  unfold OSContract.SvcEvent at h
  cases hd : (linuxOS vvar vdso fa).calls.seccomp k (callNr u) (callArgs u) <;>
    rw [hd] at h
  case killThread | killProcess | killBySignal =>
    subst o
    trivial
  case trap => exact deliver h
  case errno =>
    obtain ⟨_, _, _, _, hr⟩ := h
    exact toUser hr
  case allow | log =>
    by_cases hn : callNr u = (linuxOS vvar vdso fa).calls.nrSigreturn
    · rw [if_pos hn] at h
      rcases h with ⟨v, l', hs, hr⟩ | ⟨_, hf⟩
      · exact through (sigreturn hs) (toUser hr)
      · exact deliver hf
    · rw [if_neg hn] at h
      generalize hr0 : (linuxOS vvar vdso fa).calls.row (callNr u) = rr at h
      cases rr with
      | some row =>
        obtain ⟨r, hr, ho⟩ := h
        refine call ?_ ho
        intro e v eq
        subst r
        exact linuxRow_keeps _ row hr0 _ e v hr
      | none =>
        obtain ⟨_, _, _, _, hr⟩ := h
        exact toUser hr

/-- Every Linux event keeps the thread ids distinct in its successor record. -/
private theorem event {p t : IsaWitness.Std.State} (h : (linuxOS vvar vdso fa).Event p t k tid o) :
    Continues k o := by
  rcases h with ⟨_, _, rfl⟩ | h
  · trivial
  split at h
  · split at h
    · exact svc h
    · exact fault h
  · exact asyncEvent h

end InvRows

/-! ## The four laws (moved from OS.lean, D2656 C4) -/

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

theorem linuxOS_invLaunch : (linuxOS vvar vdso fa).InvLaunch := by
  intro s k tid h
  have ht : k.threads = [tid] := h.2.1.1
  exact ⟨by rw [ht]; exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩

theorem linuxOS_invEvent : (linuxOS vvar vdso fa).InvEvent := by
  intro s t k tid o k' hinv hev hko
  have hc := InvRows.event hev
  cases o with
  | resume r t' l =>
    cases hko
    exact ⟨hc hinv.nodup⟩
  | block l =>
    cases hko
    exact ⟨hc hinv.nodup⟩
  | terminal => cases hko

theorem linuxOS_invGhost : (linuxOS vvar vdso fa).InvGhost := by
  intro tid k k' hinv hg
  rcases hg with ⟨bs, -, rfl⟩ | ⟨bs, -, rfl⟩ <;> exact ⟨hinv.nodup⟩

theorem linuxOS_invResidency : (linuxOS vvar vdso fa).InvResidency :=
  fun _ _ _ hinv => ⟨hinv.nodup⟩

end OSWitness.Linux
end
