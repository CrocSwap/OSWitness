/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SealStep
public import IsaWitness.Std.MemModel.SinglePE

/-! # D2667 stage 2: real paths to receipts (`toReceipts`), one direction

Doug D2667, hybrid: `ToReceipts` (V1SealStep r3) is proved here. Under per-step adequacy and
`ExecutesPaths`, the receipt source whose actual receipts are the live path receipts satisfies
`StructInputs`, and every real path from an X state is an actual receipt with exactly its raw
actions, records, labels and observed sources. `structLink`/`sealLink` and their consumers are
then reused unchanged.

* A1, path lemmas: `PathOf.lengths`, `head`, `first_pre`, `last`, `step`, `chain`, `take`.
* The receipt of a path (`pathReceipt`): its sources are the observed ones and its labels are
  the observed cycles. There are no births and no repark marks: a repark is its own local law,
  `Local .repark`.
* `StructInputs`: `covers` from `ExecutesPaths`; `corresponds`, `laws`, `exec` (SCRun from
  the path's full-state chaining: one thread, so the same-thread register clause is the next
  step), `ends` (the last record's output) and `prefixes` (a prefix of a real path is a real
  path). -/
@[expose] public noncomputable section
namespace OSWitness.Standard.SealStep
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open OSWitness.Standard.V1ProcessFrame OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Standard.SealLink
open IsaWitness.Std (State)
set_option autoImplicit false

/-! ## A1 · path lemmas -/

namespace PathOf
variable {L : Type} {R : LinuxK → RunStep → L → LinuxK → Prop}
  {k kf : LinuxK} {s sf : State} {seq : List RunStep} {ks : List LinuxK} {ls : List L}

theorem lengths (h : PathOf R k s seq ks ls kf sf) :
    ks.length = seq.length + 1 ∧ ls.length = seq.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => exact ⟨by simp [ih.1], by simp [ih.2]⟩

theorem head (h : PathOf R k s seq ks ls kf sf) : ks[0]? = some k := by
  cases h <;> rfl

theorem first_pre (h : PathOf R k s seq ks ls kf sf) : ∀ st, seq[0]? = some st → st.pre = s := by
  cases h with
  | nil => intro st h; simp at h
  | cons hp _ _ =>
    intro st h
    simp at h
    subst h
    exact hp

theorem last (h : PathOf R k s seq ks ls kf sf) : ks.getLast? = some kf := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [List.getLast?_cons, ih]

theorem step (h : PathOf R k s seq ks ls kf sf) : ∀ i st, seq[i]? = some st →
    ∃ k₁ k₂ l, ks[i]? = some k₁ ∧ ks[i + 1]? = some k₂ ∧ ls[i]? = some l ∧ R k₁ st l k₂ := by
  induction h with
  | nil => intro i st h; simp at h
  | cons _ hR hrest ih =>
    intro i st hi
    cases i with
    | zero =>
      simp at hi
      subst hi
      exact ⟨_, _, _, rfl, by simpa using hrest.head, rfl, hR⟩
    | succ i =>
      simp at hi
      obtain ⟨a, b, l, h1, h2, h3, h4⟩ := ih i st hi
      exact ⟨a, b, l, by simpa using h1, by simpa using h2, by simpa using h3, h4⟩

theorem chain (h : PathOf R k s seq ks ls kf sf) :
    ∀ i a b, seq[i]? = some a → seq[i + 1]? = some b → b.pre = a.post := by
  induction h with
  | nil => intro i a b h; simp at h
  | cons _ _ hrest ih =>
    intro i a b ha hb
    cases i with
    | zero =>
      simp at ha hb
      subst ha
      exact hrest.first_pre b hb
    | succ i => exact ih i a b (by simpa using ha) (by simpa using hb)

theorem take (h : PathOf R k s seq ks ls kf sf) : ∀ n, ∃ kf' sf',
    PathOf R k s (seq.take n) (ks.take (n + 1)) (ls.take n) kf' sf' := by
  induction h with
  | nil k s =>
    intro n
    refine ⟨k, s, ?_⟩
    simpa using PathOf.nil (R := R) k s
  | @cons k k' kf s sf st o rest ks os hp hR hrest ih =>
    intro n
    cases n with
    | zero =>
      refine ⟨k, s, ?_⟩
      simpa using PathOf.nil (R := R) k s
    | succ n =>
      obtain ⟨a, b, hab⟩ := ih n
      refine ⟨a, b, ?_⟩
      simp
      exact PathOf.cons hp hR hab

end PathOf

/-! ## Atomic actions -/

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat}

theorem AtomicAction.kind {k k' : LinuxK} {st : RunStep}
    (h : AtomicAction vvar vdso fa real D tidOf main k k' st) :
    ∃ r w y sp, st.kind = .atomic r w y sp := by
  rcases h.2.1 with ⟨-, r, w, y, sp, hk, -⟩ | ⟨-, r, w, y, hk, -⟩ |
      (⟨-, r, w, y, hk, -⟩ | ⟨-, -, -, r, w, y, hk, -⟩) | ⟨-, r, w, y, hk, -⟩
  · exact ⟨_, _, _, _, hk⟩
  · exact ⟨_, _, _, _, hk⟩
  · exact ⟨_, _, _, _, hk⟩
  · exact ⟨_, _, _, _, hk⟩
  · exact ⟨_, _, _, _, hk⟩

/-- An atomic action spawns nothing and leaves every byte outside its write set unchanged. -/
theorem AtomicAction.frame {k k' : LinuxK} {st : RunStep}
    (h : AtomicAction vvar vdso fa real D tidOf main k k' st) {r w y : Nat → Prop}
    {sp : Option Nat} (hk : st.kind = .atomic r w y sp) :
    sp = none ∧ ∀ p, ¬ w p → st.post.mem[p]? = st.pre.mem[p]? := by
  refine ⟨h.2.2 r w y sp hk, fun p hw => ?_⟩
  apply Classical.byContradiction
  intro hc
  rcases h.2.1 with ⟨-, r', w', y', sp', hk', tt, -, -, hrw⟩ |
      ⟨-, r', w', y', hk', -, -, -, -, -, -, -, hw', -⟩ |
      (⟨-, r', w', y', hk', -, -, -, -, -, -, hw', -⟩ | ⟨-, -, arr, -⟩) |
      ⟨-, r', w', y', hk', -, -, -, -, hpost, -⟩
  · rw [hk] at hk'
    cases hk'
    dsimp only at hrw
    exact hw ((hrw.2.1 p).2 (Or.inr hc))
  · rw [hk] at hk'
    cases hk'
    exact hw ((hw' p).2 hc)
  · rw [hk] at hk'
    cases hk'
    exact hw ((hw' p).2 hc)
  · exact hc (by obtain ⟨_, e⟩ := arr; rw [e])
  · exact hc (by rw [hpost])

/-! ## Real paths under adequacy -/

variable {M : RealSys} {k₀ kf : LinuxK} {s₀ sf : State} {seq : List RunStep} {ks : List LinuxK}
  {ls : List (Option CycleObs × Source)}

theorem real_step (hp : RealPath M k₀ s₀ seq ks ls kf sf) {i : Nat} {st : RunStep}
    (hi : seq[i]? = some st) :
    ∃ k₁ k₂ o src, ks[i]? = some k₁ ∧ ks[i + 1]? = some k₂ ∧ ls[i]? = some (o, src) ∧
      M.step k₁ st (o, src) k₂ := by
  obtain ⟨k₁, k₂, ⟨o, src⟩, h1, h2, h3, h4⟩ := hp.step i st hi
  exact ⟨k₁, k₂, o, src, h1, h2, h3, h4⟩

theorem real_main (A : Adequate vvar vdso fa real D tidOf main M)
    (hp : RealPath M k₀ s₀ seq ks ls kf sf) {i : Nat} {st : RunStep} (hi : seq[i]? = some st) :
    st.n = main := by
  obtain ⟨k₁, k₂, o, src, -, -, -, hst⟩ := real_step hp hi
  cases o with
  | some c => exact (A.shape _ _ _ _ _ hst).1
  | none => exact (A.kernel _ _ _ _ hst).1

theorem real_noSpawn (A : Adequate vvar vdso fa real D tidOf main M)
    (hp : RealPath M k₀ s₀ seq ks ls kf sf) {i : Nat} {st : RunStep} (hi : seq[i]? = some st)
    (m : Nat) : ¬ st.spawns m := by
  intro hsp
  obtain ⟨k₁, k₂, o, src, -, -, -, hst⟩ := real_step hp hi
  unfold RunStep.spawns at hsp
  cases o with
  | some c =>
    rw [(A.shape _ _ _ _ _ hst).2.1] at hsp
    exact hsp
  | none =>
    have ha := A.kernel _ _ _ _ hst
    obtain ⟨r, w, y, sp, hk⟩ := ha.kind
    rw [hk, (ha.frame hk).1] at hsp
    exact hsp

/-! ## The receipt of a path -/

variable (vvar vdso fa main) in
/-- The receipt of a real path from `(k₀, s₀)`: its raw actions and records, the observed
cycles as labels, the observed sources, no births, live. -/
def pathReceipt (s₀ : State) (k₀ : LinuxK) (seq : List RunStep) (ks : List LinuxK)
    (ls : List (Option CycleObs × Source)) (kf : LinuxK) : Receipt where
  start := s₀
  kernel := k₀
  run := runOf vvar vdso fa main s₀ seq kf
  history := { seq := seq, ks := ks, source := fun i => ((ls[i]?).map Prod.snd).getD .user,
               birth := fun _ _ => False }
  labels := fun i => ((ls[i]?).map Prod.fst).join
  ending := none

theorem pathReceipt_source {i : Nat} {l : Option CycleObs × Source} (h : ls[i]? = some l) :
    (pathReceipt vvar vdso fa main s₀ k₀ seq ks ls kf).history.source i = l.2 := by
  simp [pathReceipt, h]

theorem pathReceipt_ok {X : LinuxK → State → Prop} (hX : X k₀ s₀)
    (hp : RealPath M k₀ s₀ seq ks ls kf sf) :
    PathReceipt vvar vdso fa main M X (pathReceipt vvar vdso fa main s₀ k₀ seq ks ls kf) :=
  ⟨hX, rfl, fun _ _ h => h, ls, kf, sf, hp, fun _ => rfl, fun _ _ h => pathReceipt_source h, rfl⟩

/-- The receipt source of the real paths from X states. -/
def pathSource (M : RealSys) (X : LinuxK → State → Prop) (termFP : LinuxK → Nat → Nat → Prop) :
    Obs where
  actual := PathReceipt vvar vdso fa main M X
  atomicOK := stepOK vvar vdso fa real D tidOf main
  termFP := termFP
  repark := fun _ _ => False

/-! ## The structural inputs -/

section
variable {X : LinuxK → State → Prop} {filters : List (List Nat)}
  {termFP : LinuxK → Nat → Nat → Prop}

theorem pathSource_covers (E : ExecutesPaths vvar vdso fa D main M X) :
    Covers vvar vdso fa D (pathSource (vvar := vvar) (vdso := vdso) (fa := fa) (real := real)
      (D := D) (tidOf := tidOf) (main := main) M X termFP) := by
  intro x
  constructor
  · intro hx
    obtain ⟨k₀, s₀, seq, ks, ls, kf, sf, hX, hp, rfl⟩ := (E x).mp hx
    exact ⟨_, pathReceipt_ok hX hp, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hX, -, -, ls, kf, sf, hp, -, -, hrun⟩ := hb
    exact (E _).mpr ⟨_, _, _, _, _, _, _, hX, hp, hrun⟩

theorem pathSource_corresponds (A : Adequate vvar vdso fa real D tidOf main M) :
    Corresponds (pathSource (vvar := vvar) (vdso := vdso) (fa := fa) (real := real)
      (D := D) (tidOf := tidOf) (main := main) M X termFP).actual main := by
  intro b hb
  obtain ⟨-, -, -, ls, kf, sf, hp, hl, -, hrun⟩ := hb
  refine ⟨by rw [hrun]; rfl, by rw [hrun]; simp [runOf], hp.head, hp.lengths.1, ?_, ?_⟩
  · intro i a ha
    obtain ⟨k₁, k₂, o, src, -, -, hli, hst⟩ := real_step hp ha
    rw [hl i, hli]
    cases o with
    | some c => exact (A.shape _ _ _ _ _ hst).2.2.2.1
    | none =>
      obtain ⟨r, w, y, sp, hk⟩ := (A.kernel _ _ _ _ hst).kind
      show Label a none
      simp only [Label, hk]
  · intro n
    rw [hrun]
    simp only [runOf]
    split
    · rename_i hn
      subst hn
      rfl
    · rename_i hn
      have : threadStates b.history.seq n = [] := by
        unfold threadStates
        rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
        intro a ha
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
        rw [real_main A hp hi]
        intro h
        simp at h
        exact hn h.1.symm
      rw [this]

theorem pathSource_laws (A : Adequate vvar vdso fa real D tidOf main M) :
    LocalLaws vvar vdso fa real D tidOf (pathSource (vvar := vvar) (vdso := vdso) (fa := fa)
      (real := real) (D := D) (tidOf := tidOf) (main := main) M X termFP) := by
  intro b hb i st k l hi hk hl'
  obtain ⟨-, -, -, ls, kf, sf, hp, -, hs, -⟩ := hb
  obtain ⟨k₁, k₂, o, src, h1, h2, h3, hst⟩ := real_step hp hi
  rw [hk] at h1
  rw [hl'] at h2
  cases h1
  cases h2
  right
  refine ⟨id, ?_⟩
  rw [hs i _ h3]
  exact (A.obs _ _ _ _ _ hst).2

theorem pathSource_exec (A : Adequate vvar vdso fa real D tidOf main M)
    (sc : SealCut tidOf main filters X) :
    CutExec real tidOf main (pathSource (vvar := vvar) (vdso := vdso) (fa := fa)
      (real := real) (D := D) (tidOf := tidOf) (main := main) M X termFP) := by
  intro b hb
  obtain ⟨hX, -, hbirth, ls, kf, sf, hp, -, -, hrun⟩ := hb
  have hth := (sc _ _ hX).1
  have hstart : ∀ n s, b.run.start n = some s → n = main ∧ s = b.start := by
    intro n s h
    rw [hrun] at h
    simp only [runOf] at h
    split at h
    · rename_i hn
      exact ⟨hn, (Option.some.inj h).symm⟩
    · cases h
  refine ⟨⟨by rw [hrun]; rfl, by rw [hrun]; simp [runOf], ?_, hp.head, hp.lengths.1, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun st h => by rw [hp.first_pre st h], fun i a c ha hc => by
      rw [hp.chain i a c ha hc], ?_⟩
    · intro i st hi
      obtain ⟨k₁, k₂, o, src, h1, h2, -, hst⟩ := real_step hp hi
      cases o with
      | some c =>
        obtain ⟨-, hk, he, -⟩ := A.shape _ _ _ _ _ hst
        rw [hk]
        exact ⟨he, A.sail _ _ _ _ _ hst⟩
      | none =>
        have ha := A.kernel _ _ _ _ hst
        obtain ⟨r, w, y, sp, hk⟩ := ha.kind
        rw [hk]
        exact ⟨⟨k₁, k₂, h1, h2, ha⟩, (ha.frame hk).2⟩
    · intro i j a c ha hc hij _ hbetween
      by_cases hj : j = i + 1
      · subst hj
        rw [hp.chain i a c ha hc]
      · have hlt : i + 1 < b.history.seq.length := by
          have := (List.getElem?_eq_some_iff.mp hc).1
          omega
        have hd := List.getElem?_eq_getElem hlt
        exact absurd (by rw [real_main A hp hd, real_main A hp ha])
          (hbetween (i + 1) _ (by omega) (by omega) hd)
  · intro i m
    refine ⟨fun h => absurd h (hbirth i m), ?_⟩
    rintro ⟨st, hi, hsp⟩
    exact absurd hsp (real_noSpawn A hp hi m)
  · intro i st s hi hs hno
    obtain ⟨-, rfl⟩ := hstart _ _ hs
    cases i with
    | zero => rw [hp.first_pre st hi]
    | succ i =>
      have hlt : 0 < b.history.seq.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1
        omega
      have hd := List.getElem?_eq_getElem hlt
      exact absurd (by rw [real_main A hp hd, real_main A hp hi]) (hno 0 _ (by omega) hd)
  · intro j st hj hn
    rw [hrun] at hn
    simp only [runOf, real_main A hp hj, if_true] at hn
    cases hn
  · intro i s hs
    obtain ⟨rfl, -⟩ := hstart _ _ hs
    rw [hth]
    exact List.mem_cons_self ..
  · intro i j s t hi hj _
    rw [(hstart _ _ hi).1, (hstart _ _ hj).1]

theorem pathSource_ends :
    EndLaws vvar vdso fa real tidOf main (pathSource (vvar := vvar) (vdso := vdso) (fa := fa)
      (real := real) (D := D) (tidOf := tidOf) (main := main) M X termFP) := by
  intro b hb kf' sf' hlast _
  obtain ⟨-, hend, -, ls, kf, sf, hp, -, -, hrun⟩ := hb
  rw [hend, hrun]
  have h := hp.last
  rw [hlast] at h
  cases h
  rfl

theorem pathSource_prefixes :
    Prefixes (pathSource (vvar := vvar) (vdso := vdso) (fa := fa) (real := real) (D := D)
      (tidOf := tidOf) (main := main) M X termFP) := by
  intro b hb n _
  obtain ⟨hX, -, -, ls, kf, sf, hp, hl, hs, hrun⟩ := hb
  obtain ⟨kf', sf', hp'⟩ := hp.take n
  refine ⟨Receipt.mk b.start b.kernel
      (runOf vvar vdso fa main b.start (b.history.seq.take n) kf')
      ⟨b.history.seq.take n, b.history.ks.take (n + 1), b.history.source, fun _ _ => False⟩
      (fun i => (((ls.take n)[i]?).map Prod.fst).join) none,
    ⟨hX, rfl, fun _ _ h => h, ls.take n, kf', sf', hp', fun _ => rfl, fun i l h => ?_, rfl⟩,
    rfl, rfl, by rw [hrun]; rfl, rfl, rfl, rfl, fun i hi => ⟨rfl, ?_, Iff.rfl⟩⟩
  · rw [List.getElem?_take] at h
    split at h
    · exact hs i l h
    · cases h
  · show (((ls.take n)[i]?).map Prod.fst).join = b.labels i
    rw [hl i, List.getElem?_take, if_pos hi]

end

/-- **D2667: paths to receipts.** `ToReceipts` (V1SealStep r3) holds. The source is
`pathSource`. -/
theorem toReceipts (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (M : RealSys) (X : LinuxK → State → Prop)
    (filters : List (List Nat)) (termFP : LinuxK → Nat → Nat → Prop) :
    ToReceipts vvar vdso fa real D tidOf main M X filters termFP := by
  intro A E sc pol
  refine ⟨pathSource (vvar := vvar) (vdso := vdso) (fa := fa) (real := real) (D := D)
      (tidOf := tidOf) (main := main) M X termFP, rfl, rfl, ?_, fun b hb => hb,
    ⟨pathSource_covers E, fun b hb => hb.1, sc, pol, pathSource_corresponds A,
      pathSource_laws A, pathSource_exec A sc, pathSource_ends, pathSource_prefixes⟩⟩
  intro k₀ s₀ seq ks ls kf sf hX hp
  exact ⟨_, pathReceipt_ok hX hp, rfl, rfl, rfl, rfl, fun _ => rfl,
    fun _ _ h => pathReceipt_source h⟩

/-! ## The planned memory direction -/

open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge in
/-- **D2667: the memory direction.** On the real cycles, C2 conformance, single-threadedness,
walk-write separation (`CoveredTTW armCls`) and range give `ReadsLatest`. Each real cycle's
trace is executed, so C2 gives a consistent realizing execution. O-B3b (IW
`singlePE_obligationV2`) makes it single-PE, hence `Sequential`. Then every read's source is the
latest earlier write (`srcf_eq_src_seq`), whose value is Sail's byte (`toExec_val_ttw`), as in
IW `obs_eq_replay_seq` with `CoveredTTW` in place of `Covered`. -/
theorem readsLatest_of_planned (M : RealSys) (C : ChipMemConfig) : PlannedMemEquiv M C := by
  intro hC2 hprem k st c src k' hst
  obtain ⟨hst1, hcov, hrange⟩ := hprem k st c src k' hst
  refine ⟨hst1, ?_⟩
  let cyc : Conformance.HwTrace → Prop :=
    fun tr => ∃ k st c src k', M.step k st (some c, src) k' ∧ tr = toIface c.trace
  have hx : cyc (toIface c.trace) := ⟨k, st, c, src, k', hst, rfl⟩
  have hfmt : SailFormat cyc := by
    rintro tr ⟨_, _, c', _, _, _, h⟩
    exact ⟨c'.trace, h⟩
  have hC2' : Conformance.ConformsTraceV2 C cyc := hC2
  obtain ⟨ex, hreal, hcons⟩ := hC2' (toIface c.trace) hx
  obtain ⟨hsp⟩ := singlePE_obligationV2 C.variant cyc hfmt (toIface c.trace) ex hx hst1 hreal
  have hwf : ex.WellFormed C.variant := hreal.1.2.2.2.2.2.2.2.2.2.2.2
  have hseq : SinglePE.Sequential C.variant ex :=
    SinglePE.singlePE_consistent_implies_sequential C.variant ex hsp hwf hcons
  obtain ⟨srcf, hv, rfl⟩ := realizesV2_bridge C.variant c.trace ex hreal
  intro i hr
  rw [← hv.val i hr, Thread.srcf_eq_src_seq C.variant hv hseq i hr]
  have h2 := Thread.toExec_val_ttw Thread.armCls c.trace.log c.trace.mem hcov hrange i
  simp only [Thread.evVal, hr, Bool.false_eq_true, ite_false] at h2
  exact h2

end OSWitness.Standard.SealStep
end
