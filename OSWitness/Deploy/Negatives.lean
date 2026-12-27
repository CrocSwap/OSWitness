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
open IsaWitness.Std (State)
set_option autoImplicit false

variable {O : OSContract}

/-- (a): a vvar update never changes a user register. -/
theorem vvar_keeps_regs {k : O.K} {u u' : UserSide} (h : VvarUpdate O k u u') :
    u'.regs = u.regs := h.1

/-- No named external effect changes X0. -/
theorem env_keeps_x0 {k k' : O.K} {tid : O.Tid} {u u' : UserSide} (h : EnvStep O k tid u k' u') :
    u'.regs.gpr 0 = u.regs.gpr 0 := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | h | h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, rfl⟩
  · rw [h.1]
  · rw [h.1]
  · rw [h.2.1]
  · rw [h.2.1]
  · exact rseq_keeps_x0 h
  · rw [h.1]
  · rfl

/-- A-F7: a peer never writes a byte of this thread's own footprint that is not a sync location,
when footprints are disjoint. -/
theorem peer_not_in_own (h : O.FootprintsDisjoint) {k : O.K} (hi : O.inv k) {tid : O.Tid}
    {u u' : UserSide} {va : VA} (p : O.PeerWrite k tid u u') (own : O.threads.footprint k tid va) :
    u'.mem va = u.mem va := by
  apply Classical.byContradiction; intro ne
  rcases p.2.2 va ne with hs | ⟨tid', hne, hf⟩
  · exact h.2 k hi tid va hs own
  · exact h.1 k hi tid tid' va (Ne.symm hne) own hf

/-- V1: a translation-table walk read is never a data access, so walks never race. -/
theorem walk_not_data {pa size : Nat} {va : Option Nat} {tag : Bool} {p : Nat} :
    ¬ readsPA (.memRead pa size va (.AK_ttw ()) tag) p := by
  simp [readsPA, IsaWitness.Std.AccessEvent.readsPA, IsaWitness.Std.AccessEvent.DataKind]

/-- A-F7e (D1573): an acquire exclusive (LDAXR) or an acquire LSE atomic is not a synchronizing
access; only the LDAR/STLR family is. -/
theorem acquireExclusive_not_sync {pa : Nat} {sz : Nat} {va : Option Nat} {tag : Bool}
    (h : isSyncAccess (.memRead pa sz va (.AK_explicit ⟨.AV_exclusive, .AS_rel_or_acq⟩) tag)) :
    False := by
  simp [isSyncAccess, IsaWitness.Std.AccessEvent.isSyncAccess] at h

theorem acquireRmw_not_sync {pa : Nat} {sz : Nat} {va : Option Nat} {tag : Bool}
    (h : isSyncAccess (.memRead pa sz va (.AK_explicit ⟨.AV_atomic_rmw, .AS_rel_or_acq⟩) tag)) :
    False := by
  simp [isSyncAccess, IsaWitness.Std.AccessEvent.isSyncAccess] at h

/-- DRAFT 5c: the instruction class admits LDAR/STLR (all sizes) and excludes LDLAR/STLLR (LOR).
Encodings: LDAR X0,[X0] 0xC8DFFC00; STLR X0,[X0] 0xC89FFC00; LDARB 0x08DFFC00; STLRH 0x489FFC00;
LDLAR X0,[X0] 0xC8DF7C00; STLLR X0,[X0] 0xC89F7C00; LDAXR X0,[X0] 0xC85FFC00. -/
theorem ldarStlrClass_examples :
    ldarStlrClass 0xC8DFFC00#32 ∧ ldarStlrClass 0xC89FFC00#32 ∧ ldarStlrClass 0x08DFFC00#32 ∧
    ldarStlrClass 0x489FFC00#32 ∧ ¬ ldarStlrClass 0xC8DF7C00#32 ∧ ¬ ldarStlrClass 0xC89F7C00#32 ∧
    ¬ ldarStlrClass 0xC85FFC00#32 := by
  unfold ldarStlrClass IsaWitness.Std.AccessEvent.ldarStlrClass
  decide

/-- D1580, burn-3 T1: a sequential run never spawns a thread. -/
theorem seqRunK_no_spawn {real : Type} [SailReal real] {D : DeploymentConstraints O}
    {tidOf : Nat → O.Tid} {main : Nat} {x : RealRun} {k0 : O.K} {seq : List RunStep}
    {ks : List O.K} (h : SeqRunK O real D tidOf main x k0 seq ks) {i m : Nat} {st : RunStep}
    (hi : seq[i]? = some st) : ¬ st.spawns m := by
  unfold RunStep.spawns
  match hk : st.kind with
  | .cycle => simp
  | .atomic r w y sp =>
    have := h.2.2.2.2.2.1 i st r w y sp hi hk
    subst this; simp

/-- burn-3 T1: `SingleThread` is about the run: a run where a second thread starts is not
single-threaded. -/
theorem singleThread_no_second {main n : Nat} {x : RealRun} {s : State} (hn : n ≠ main)
    (hs : x.start n = some s) : ¬ SingleThread main x := fun h => by
  rw [(h n hn).1] at hs; cases hs

/-- D1580 non-vacuity: a one-cycle run satisfies `SeqAArch64`'s conclusion. From the launch
state `s` of `main` (with kernel state `k0`, grounded at the declared footprint, D2055), one Sail cycle `s → s'` whose user-visible result is
the run's recorded state, with output what `k0` records, is a reproducing sequential run. -/
theorem seqAArch64_one_cycle {real : Type} [SailReal real] {D : DeploymentConstraints O}
    {tidOf : Nat → O.Tid} {main : Nat} {x : RealRun} {s s' : State} {k0 : O.K}
    {termFP : O.K → O.Tid → Nat → Prop}
    (hstart : x.start main = some s) (hinit : O.launch.init s k0 (tidOf main))
    (hground : LaunchGroundAt O D s k0 (tidOf main))
    (hmem : s.mem = x.init) (hcyc : SailCycleV42 real s s')
    (hel : s.regs.PSTATE.EL = 0#2 ∧ s'.regs.PSTATE.EL = 0#2)
    (hstates : (x.states main).map userSide = [userSide s']) (hout : O.Output k0 = x.output) :
    SeqAArch64 O real D tidOf termFP none main x := by
  intro _
  refine ⟨k0, [⟨main, false, .cycle, s, s'⟩], [k0, k0], k0, ⟨s, hstart, hinit⟩,
    fun s₁ h₁ => by rw [hstart] at h₁; cases h₁; exact hground, ?_, ?_, rfl,
    s, s', hstart, rfl, hout⟩
  · refine ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i st hi
      match i, hi with
      | 0, hi => cases hi; exact ⟨rfl, hcyc⟩
    · intro st hi; cases hi; exact hmem
    · intro i a b ha hb
      match i, ha, hb with
      | 0, _, hb => simp at hb
    · intro i j a b ha hb hij _ _
      match i, j, ha, hb with
      | 0, 0, _, _ => omega
      | 0, _ + 1, _, hb => simp at hb
    · intro i st s0 hi hs _
      match i, hi with
      | 0, hi => cases hi; rw [hstart] at hs; cases hs; rfl
    · intro j b hb hn
      match j, hb with
      | 0, hb => cases hb; rw [hstart] at hn; cases hn
    · intro i st hi
      match i, hi with
      | 0, hi => cases hi; rfl
    · intro i st r w y sp hi hk
      match i, hi with
      | 0, hi => cases hi; cases hk
    · intro i st k hi _ hk
      match i, hi with
      | 0, hi => simp at hk ⊢; exact hk
    · intro i st hi _
      match i, hi with
      | 0, hi => cases hi; exact hel
  · simp [threadStates, hstates]

/-- D1583 sanity bound: `Trust` is satisfiable. For a deployment with no executions (e.g.
`Executes := fun _ => False`) it holds vacuously; this only shows the shape is consistent, not that
any real deployment meets it. -/
theorem trust_of_no_executions {real : Type} [SailReal real] {D : DeploymentConstraints O}
    {tidOf : Nat → O.Tid} {main : Nat} {termFP : O.K → O.Tid → Nat → Prop}
    {Ending : RealRun → Option Stop → Prop} (h : ∀ x, ¬ D.Executes x) :
    Trust O real D tidOf termFP Ending main :=
  fun x hx => absurd hx (h x)

end OSWitness.Deploy
end
