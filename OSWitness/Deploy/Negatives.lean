/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Env
public import OSWitness.Deploy.Premise
public import OSWitness.Contract.Negatives
/-!
# Non-vacuity of the named external effects (DESIGN §13 A-F11, A-F2). Shape lemmas only.
-/
@[expose] public section
namespace OSWitness.Deploy
open Sail OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable {O : OSContract}

/-- (a): a vvar update never changes a user register. -/
theorem vvar_keeps_regs {k : O.K} {u u' : UserSide} (h : VvarUpdate O k u u') :
    u'.regs = u.regs := h.1

/-- No named external effect changes X0. -/
theorem env_keeps_x0 {k k' : O.K} {tid : O.Tid} {u u' : UserSide} (h : EnvStep O k tid u k' u') :
    u'.regs.gpr 0 = u.regs.gpr 0 := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | h | h | ⟨-, h⟩ | ⟨-, h⟩
  · rw [h.1]
  · rw [h.1]
  · rw [h.2.1]
  · rw [h.2.1]
  · exact rseq_keeps_x0 h
  · rw [h.1]

/-- A-F7: a peer never writes a byte of this thread's own footprint that is not a sync location,
when footprints are disjoint. -/
theorem peer_not_in_own (h : O.FootprintsDisjoint) {k : O.K} {tid : O.Tid} {u u' : UserSide}
    {va : VA} (p : O.PeerWrite k tid u u') (own : O.threads.footprint k tid va) :
    u'.mem va = u.mem va := by
  apply Classical.byContradiction; intro ne
  rcases p.2.2 va ne with hs | ⟨tid', hne, hf⟩
  · exact h.2 k tid va hs own
  · exact h.1 k tid tid' va (Ne.symm hne) own hf

/-- V5 non-vacuity: the run guarantees are satisfiable. With one owner of all memory and no
synchronization locations (a one-thread contract), every run meets them. -/
theorem runGuarantees_of_owner {real : Type} [SailReal real] {D : DeploymentConstraints O}
    {tidOf : Nat → O.Tid} {main : Nat} {x : RealRun}
    (hf : ∀ k tid va, O.threads.footprint k tid va) (hs : ∀ k va, ¬ O.threads.syncLocs k va) {g : GhostPlan O} :
    RunGuarantees O real D tidOf g main x := by
  intro k0 seq ks _ _ i st k k' _ _ _
  refine ⟨fun _ => ⟨fun va _ => Or.inl (hf _ _ _), ?_⟩, fun _ _ _ _ va _ => Or.inl (hf _ _ _)⟩
  intro e _ p va me _ hsync
  exact absurd hsync (hs _ _)

/-- V1: a translation-table walk read is never a data access, so walks never race. -/
theorem walk_not_data {pa size : Nat} {va : Option Nat} {tag : Bool} {p : Nat} :
    ¬ readsPA (.memRead pa size va (.AK_ttw ()) tag) p := by
  simp [readsPA, DataKind]

/-- A-F7d: the environment exemption never excuses a conflict between two program threads. Any
adjacent conflicting, not-both-sync accesses of different threads are a race, whatever is exempt. -/
theorem thread_conflict_races (exempt : Nat → Nat → Prop) {seq : List RunStep} {i p : Nat}
    {a b : RunStep} (ha : seq[i]? = some a) (hb : seq[i + 1]? = some b)
    (ea : a.env = false) (eb : b.env = false) (hn : a.n ≠ b.n)
    (hc : a.writes p ∧ (b.reads p ∨ b.writes p) ∨ b.writes p ∧ a.reads p)
    (hs : ¬ (a.syncAt p ∧ b.syncAt p)) : Race exempt seq := by
  refine ⟨i, a, b, p, ha, hb, ?_, hc, hs, ?_⟩
  · simp [RunStep.agent, ea, eb, hn]
  · simp [ea, eb]

/-- burn-3 W1: a content-preserving environment step (migration, compaction, KSM) is exempt at every
byte, so it races with no program access. -/
theorem contentPreserving_exempt {seq : List RunStep} {ks : List O.K} {i p : Nat} {st : RunStep}
    {k k' : O.K} (hs : seq[i]? = some st) (hk : ks[i]? = some k) (hk' : ks[i + 1]? = some k')
    (hc : ∀ va, O.space.content k' (userSide st.post) va = O.space.content k (userSide st.pre) va) :
    EnvExempt O seq ks i p :=
  ⟨st, k, hs, hk, Or.inr (Or.inr ⟨k', hk', fun ⟨va, _, _, _, hne⟩ => hne (hc va)⟩)⟩

/-- burn-3 W1: a byte whose content an environment step changes (`LazyZero` on a MADV_FREE page) is
exempt only through the kernel-written regions; otherwise its conflicts still count. -/
theorem contentWrite_not_exempt {seq : List RunStep} {ks : List O.K} {i p : Nat} {st : RunStep}
    {k k' : O.K} (hs : seq[i]? = some st) (hk : ks[i]? = some k) (hk' : ks[i + 1]? = some k')
    (hw : ContentWrite O k k' st p) (hv : ¬ BufPA st.pre (O.provided.kernelRegions k) p)
    (hr : ¬ ∃ tid r, O.threads.rseq k tid = some r ∧ BufPA st.pre r.kernelFields p) :
    ¬ EnvExempt O seq ks i p := by
  rintro ⟨st', k1, hs', hk1, h | h | ⟨k2, hk2, hn⟩⟩
  · rw [hs] at hs'; rw [hk] at hk1; cases hs'; cases hk1; exact hv h
  · rw [hs] at hs'; rw [hk] at hk1; cases hs'; cases hk1; exact hr h
  · rw [hs] at hs'; rw [hk] at hk1; rw [hk'] at hk2; cases hs'; cases hk1; cases hk2; exact hn hw

/-- burn-3 V5', D1570: two-or-more-thread non-vacuity. Each thread's footprint is its own stack, the
stacks are disjoint and there are no synchronization locations. Then `FootprintsDisjoint` holds
(a legal multi-thread contract), and the run guarantees hold for any program whose cycles write only
the running thread's stack and whose calls declare writes only there (stack-only writes). -/
theorem runGuarantees_of_stacks {real : Type} [SailReal real] {D : DeploymentConstraints O}
    {tidOf : Nat → O.Tid} {main : Nat} {x : RealRun} {g : GhostPlan O} (stack : O.Tid → Buffer)
    (hf : ∀ k tid va, O.threads.footprint k tid va ↔ InBuffers [stack tid] va)
    (hs : ∀ k va, ¬ O.threads.syncLocs k va)
    (hd : ∀ tid tid' va, tid ≠ tid' → InBuffers [stack tid] va → ¬ InBuffers [stack tid'] va)
    (hc : ∀ k0 seq ks (i : Nat) (st : RunStep), SCRunK O real D tidOf g x k0 seq ks → seq[i]? = some st →
      st.kind = .cycle → ∀ va, userMem st.post va ≠ userMem st.pre va →
        InBuffers [stack (tidOf st.n)] va)
    (hw : ∀ k0 seq ks (i : Nat) (st : RunStep) t, SCRunK O real D tidOf g x k0 seq ks → seq[i]? = some st →
      EntryStep real st.pre t → ∀ va, InBuffers (O.calls.writesOf (callNr (userSide t))
        (callArgs (userSide t))) va → InBuffers [stack (tidOf st.n)] va) :
    O.FootprintsDisjoint ∧ RunGuarantees O real D tidOf g main x := by
  refine ⟨⟨fun k tid tid' va hne h1 h2 => hd tid tid' va hne ((hf k tid va).1 h1) ((hf k tid' va).1 h2),
    fun k _ va h => absurd h (hs k va)⟩, ?_⟩
  intro k0 seq ks _ hr i st k k' hi _ _
  refine ⟨fun hcy => ⟨fun va hva => Or.inl ((hf k _ va).2 (hc k0 seq ks i st hr hi hcy va hva)), ?_⟩,
    fun _ t ht _ va hva => Or.inl ((hf k' _ va).2 (hw k0 seq ks i st t hr hi ht va hva))⟩
  intro e _ p va me _ hsync
  exact absurd hsync (hs _ _)

/-- A-F7e (D1573): an acquire exclusive (LDAXR) or an acquire LSE atomic is not a synchronizing
access; only the LDAR/STLR family is. -/
theorem acquireExclusive_not_sync {pa : Nat} {sz : Nat} {va : Option Nat} {tag : Bool}
    (h : isSyncAccess (.memRead pa sz va (.AK_explicit ⟨.AV_exclusive, .AS_rel_or_acq⟩) tag)) :
    False := by
  simp [isSyncAccess] at h

theorem acquireRmw_not_sync {pa : Nat} {sz : Nat} {va : Option Nat} {tag : Bool}
    (h : isSyncAccess (.memRead pa sz va (.AK_explicit ⟨.AV_atomic_rmw, .AS_rel_or_acq⟩) tag)) :
    False := by
  simp [isSyncAccess] at h

/-- DRAFT 5c: the instruction class admits LDAR/STLR (all sizes) and excludes LDLAR/STLLR (LOR).
Encodings: LDAR X0,[X0] 0xC8DFFC00; STLR X0,[X0] 0xC89FFC00; LDARB 0x08DFFC00; STLRH 0x489FFC00;
LDLAR X0,[X0] 0xC8DF7C00; STLLR X0,[X0] 0xC89F7C00; LDAXR X0,[X0] 0xC85FFC00. -/
theorem ldarStlrClass_examples :
    ldarStlrClass 0xC8DFFC00#32 ∧ ldarStlrClass 0xC89FFC00#32 ∧ ldarStlrClass 0x08DFFC00#32 ∧
    ldarStlrClass 0x489FFC00#32 ∧ ¬ ldarStlrClass 0xC8DF7C00#32 ∧ ¬ ldarStlrClass 0xC89F7C00#32 ∧
    ¬ ldarStlrClass 0xC85FFC00#32 := by
  simp only [ldarStlrClass]; decide

end OSWitness.Deploy
end
