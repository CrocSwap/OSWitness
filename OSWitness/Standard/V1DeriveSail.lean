/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1ToReceipts

/-!
# D2723 Tranche 1: Retiring `OSWitness.Standard.SealStep.AdequateSail` by derivation

Derives `AdequateSail real M` (`SailCycleV42 real st.pre st.post` on every observed real user cycle)
from `AdequateShape`, `AdequateIsa`, and `ReadsLatest` (which in turn follows from `RealC2` and
`RealTraceShape` via `readsLatest_of_planned`, using TTW-aware `CoveredTTW` — never ordinary
`Covered` and never referencing `AdequateSail`):

1. `rv_eq_obs_of_readsLatest`: byte-list extensionality from `ReadsLatest c` to
   `c.trace.bs.map rv = obsList c.trace` (TTW-aware; mirrors IW `ExecRun.lean:157–173`).
2. `userCycleSCRun_of_readsLatest`: composes `HwISA`, `readsAgree_of_rv`, and
   `topLevel_readLogged` to obtain `UserCycleSCRun` (mirrors IW `ExecRun.lean:175–193`).
3. `sailCycle_of_label_isa_readsLatest`: composes `Label st (some c)`, `PointwiseHwISAC real c`,
   and `ReadsLatest c` via `resetSeeV42` commutation and `withMem` split (mirrors
   `Deploy/MemLink/Proof.lean:25–47`) to obtain `SailCycleV42 real st.pre st.post`.
4. `adequateSail_of_shape_isa_mem`, `adequateSail_of_planned`: derive `AdequateSail real M`.
5. `adequate_of_derivedSail`, `adequate_of_planned`, `toReceipts_of_derivedSail`,
   `toReceipts_of_planned`: adapters furnishing existing `Adequate` and preserving the full
   `ToReceipts` / `Observed` conclusion without modifying any signed statement.
6. Negative controls (`neg_wrong_label_no_sail`, `neg_mismatched_postMem_no_sail`,
   `neg_mismatched_postMem_exists`): prove that wrong label or mismatched post-memory is rejected
   against `SailCycleV42`.
-/

@[expose] public noncomputable section
namespace OSWitness.Standard.SealStep
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open OSWitness.Standard.V1ProcessFrame OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open OSWitness.Standard.SealLink
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

/-! ## 1. TTW-aware replay derivation from `ReadsLatest` + `PointwiseHwISAC` + `Label` -/

/-- Byte-list extensionality from `ReadsLatest c` (TTW-aware; does not require ordinary `Covered`).
On writes both `rv` and `obsList` are `none`; on reads `ReadsLatest` supplies `obs i = val`. -/
theorem rv_eq_obs_of_readsLatest {c : CycleObs} (hRL : ReadsLatest c) :
    c.trace.bs.map rv = obsList c.trace := by
  apply List.ext_getElem (by simp [obsList])
  intro i h1 h2
  have hi : i < c.trace.bs.length := by simpa using h1
  simp only [List.getElem_map, obsList, List.getElem_ofFn, rv, Fin.getElem_fin]
  by_cases hw : c.trace.bs[i].isWrite = true
  · simp [hw]
  · have hr : c.trace.bs[i].isWrite = false := by
      cases hb : c.trace.bs[i].isWrite with
      | true => exact (hw hb).elim
      | false => rfl
    have hval := hRL.2 ⟨i, hi⟩ hr
    simp only [Fin.getElem_fin] at hval
    simp [hr, hval]

/-- TTW-aware `UserCycleSCRun` from `ReadsLatest c` and `HwISA` via `readsAgree_of_rv` and
`topLevel_readLogged` (does not use `b3_userCycleSCRun` or ordinary `Covered`). -/
theorem userCycleSCRun_of_readsLatest (real : Type) [SailReal real]
    {c : CycleObs} {m' : Mem} (hRL : ReadsLatest c)
    (hisa : HwISA (IsaWitness.Std.Cycle.machineTop real) c.trace (resetSeeV42 c.pre) m') :
    UserCycleSCRun (IsaWitness.Std.Cycle.machineTop real) c.trace (resetSeeV42 c.pre) m' := by
  obtain ⟨hlog, hobs, hside⟩ := hisa
  let s : State := { resetSeeV42 c.pre with mem := m' }
  have hagree : ReadsAgree s.mem c.trace.mem
      (newEvents s (IsaWitness.Std.Cycle.machineTop real s)) := by
    rw [hlog]
    exact readsAgree_of_rv Thread.armCls c.trace.log m' c.trace.mem 0 0
      (hobs.trans (rv_eq_obs_of_readsLatest hRL).symm) hside
  have hrun := (topLevel_readLogged (real := real) ()).2 s c.trace.mem hagree
  rw [hlog] at hrun
  have hs : ({ s with mem := c.trace.mem } : State) = { resetSeeV42 c.pre with mem := c.trace.mem } :=
    rfl
  rw [hs] at hrun
  refine ⟨hrun, ?_⟩
  unfold IsaWitness.Std.Cycle.machineTop
  rw [hrun]
  unfold newEvents
  rw [finSt_withMem]
  exact hlog

/-- Single-cycle Sail derivation: `Label st (some c)` + `PointwiseHwISAC real c` + `ReadsLatest c`
yield `SailCycleV42 real st.pre st.post`. -/
theorem sailCycle_of_label_isa_readsLatest (real : Type) [SailReal real]
    {st : RunStep} {c : CycleObs}
    (hkind : st.kind = .cycle)
    (hlab : Label st (some c))
    (hisa : PointwiseHwISAC real c)
    (hRL : ReadsLatest c) :
    SailCycleV42 real st.pre st.post := by
  unfold Label at hlab
  rw [hkind] at hlab
  obtain ⟨c', hcEq, hpre, hpost⟩ := hlab
  injection hcEq with hcEq
  subst c'
  obtain ⟨m', hI, hok⟩ := hisa
  have hU : UserCycleSCRun (IsaWitness.Std.Cycle.machineTop real) c.trace (resetSeeV42 c.pre) m' :=
    userCycleSCRun_of_readsLatest real hRL hI
  rw [hpre, hpost]
  unfold SailCycleV42 CycleObs.start
  have e1 : resetSeeV42 { c.pre with mem := c.trace.mem } =
      { resetSeeV42 c.pre with mem := c.trace.mem } := rfl
  rw [e1, hU.1]
  generalize IsaWitness.Std.Cycle.machineTop real { resetSeeV42 c.pre with mem := m' } = r at hok ⊢
  cases r with
  | ok a u =>
    simp only [withMem, EStateM.Result.ok.injEq] at hok ⊢
    rw [← hok.2]
    cases a
    exact ⟨trivial, rfl⟩
  | error e u => simp [withMem] at hok

/-! ## 2. Retiring `AdequateSail` and furnishing existing signed `Adequate` -/

/-- Derive `AdequateSail real M` directly from `AdequateShape`, `AdequateIsa`, and `ReadsLatest`. -/
theorem adequateSail_of_shape_isa_mem (real : Type) [SailReal real] (main : Nat) (M : RealSys)
    (hshape : AdequateShape main M)
    (hisa : AdequateIsa real M)
    (hmem : ∀ k st c src k', M.step k st (some c, src) k' → ReadsLatest c) :
    AdequateSail real M := by
  intro k st c src k' hst
  obtain ⟨_, hkind, _, hlab, _, _, _⟩ := hshape k st c src k' hst
  exact sailCycle_of_label_isa_readsLatest real hkind hlab
    (hisa k st c src k' hst) (hmem k st c src k' hst)

/-- Derive `AdequateSail real M` directly from `AdequateShape`, `AdequateIsa`, `RealC2`, and
`RealTraceShape` via `readsLatest_of_planned` (which uses TTW-aware `CoveredTTW` and never
references `AdequateSail`). -/
theorem adequateSail_of_planned (real : Type) [SailReal real] (main : Nat)
    (M : RealSys) (C : ChipMemConfig)
    (hshape : AdequateShape main M)
    (hisa : AdequateIsa real M)
    (hC2 : RealC2 M C)
    (hTrace : RealTraceShape M) :
    AdequateSail real M :=
  adequateSail_of_shape_isa_mem real main M hshape hisa
    (readsLatest_of_planned M C hC2 hTrace)

/-- Adapter furnishing existing `Adequate` without an independent `AdequateSail` premise
(signed statements stay intact). -/
theorem adequate_of_derivedSail
    (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (M : RealSys)
    (hshape : AdequateShape main M)
    (hisa : AdequateIsa real M)
    (hmem : ∀ k st c src k', M.step k st (some c, src) k' → ReadsLatest c)
    (hkernel : AdequateKernel vvar vdso fa real D tidOf main M)
    (hobs : AdequateObs vvar vdso fa real D tidOf M) :
    Adequate vvar vdso fa real D tidOf main M where
  shape := hshape
  isa := hisa
  sail := adequateSail_of_shape_isa_mem real main M hshape hisa hmem
  mem := hmem
  kernel := hkernel
  obs := hobs

/-- Adapter furnishing existing `Adequate` from `RealC2` + `RealTraceShape` without independent
`AdequateSail` or `ReadsLatest` premises (signed statements stay intact). -/
theorem adequate_of_planned
    (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (M : RealSys) (C : ChipMemConfig)
    (hshape : AdequateShape main M)
    (hisa : AdequateIsa real M)
    (hC2 : RealC2 M C)
    (hTrace : RealTraceShape M)
    (hkernel : AdequateKernel vvar vdso fa real D tidOf main M)
    (hobs : AdequateObs vvar vdso fa real D tidOf M) :
    Adequate vvar vdso fa real D tidOf main M :=
  adequate_of_derivedSail vvar vdso fa real D tidOf main M hshape hisa
    (readsLatest_of_planned M C hC2 hTrace) hkernel hobs

/-- `ToReceipts` (preserving the full `Observed` / `StructInputs` conclusion) without an
independent `AdequateSail` premise, given `ReadsLatest`. -/
theorem toReceipts_of_derivedSail
    (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (M : RealSys)
    (X : LinuxK → State → Prop) (filters : List (List Nat))
    (termFP : LinuxK → Nat → Nat → Prop)
    (hshape : AdequateShape main M)
    (hisa : AdequateIsa real M)
    (hmem : ∀ k st c src k', M.step k st (some c, src) k' → ReadsLatest c)
    (hkernel : AdequateKernel vvar vdso fa real D tidOf main M)
    (hobs : AdequateObs vvar vdso fa real D tidOf M)
    (hExec : ExecutesPaths vvar vdso fa D main M X)
    (hCut : SealCut tidOf main filters X)
    (hPol : Policy fa filters) :
    ∃ S : Obs, S.termFP = termFP ∧ S.atomicOK = stepOK vvar vdso fa real D tidOf main ∧
      (∀ k₀ s₀ seq ks ls kf sf, X k₀ s₀ → RealPath M k₀ s₀ seq ks ls kf sf →
        ∃ b, S.actual b ∧ b.kernel = k₀ ∧ b.start = s₀ ∧ b.history.seq = seq ∧
          b.history.ks = ks ∧ (∀ i, b.labels i = ((ls[i]?).map Prod.fst).join) ∧
          ∀ i l, ls[i]? = some l → b.history.source i = l.2) ∧
      (∀ b, S.actual b → PathReceipt vvar vdso fa main M X b) ∧
      StructInputs vvar vdso fa real D tidOf main filters S X :=
  toReceipts vvar vdso fa real D tidOf main M X filters termFP
    (adequate_of_derivedSail vvar vdso fa real D tidOf main M hshape hisa hmem hkernel hobs)
    hExec hCut hPol

/-- `ToReceipts` (preserving the full `Observed` / `StructInputs` conclusion) without an
independent `AdequateSail` premise. -/
theorem toReceipts_of_planned
    (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
    (real : Type) [SailReal real] (D : DeploymentConstraints (linuxOS vvar vdso fa))
    (tidOf : Nat → Nat) (main : Nat) (M : RealSys) (C : ChipMemConfig)
    (X : LinuxK → State → Prop) (filters : List (List Nat))
    (termFP : LinuxK → Nat → Nat → Prop)
    (hshape : AdequateShape main M)
    (hisa : AdequateIsa real M)
    (hC2 : RealC2 M C)
    (hTrace : RealTraceShape M)
    (hkernel : AdequateKernel vvar vdso fa real D tidOf main M)
    (hobs : AdequateObs vvar vdso fa real D tidOf M)
    (hExec : ExecutesPaths vvar vdso fa D main M X)
    (hCut : SealCut tidOf main filters X)
    (hPol : Policy fa filters) :
    ∃ S : Obs, S.termFP = termFP ∧ S.atomicOK = stepOK vvar vdso fa real D tidOf main ∧
      (∀ k₀ s₀ seq ks ls kf sf, X k₀ s₀ → RealPath M k₀ s₀ seq ks ls kf sf →
        ∃ b, S.actual b ∧ b.kernel = k₀ ∧ b.start = s₀ ∧ b.history.seq = seq ∧
          b.history.ks = ks ∧ (∀ i, b.labels i = ((ls[i]?).map Prod.fst).join) ∧
          ∀ i l, ls[i]? = some l → b.history.source i = l.2) ∧
      (∀ b, S.actual b → PathReceipt vvar vdso fa main M X b) ∧
      StructInputs vvar vdso fa real D tidOf main filters S X :=
  toReceipts vvar vdso fa real D tidOf main M X filters termFP
    (adequate_of_planned vvar vdso fa real D tidOf main M C hshape hisa hC2 hTrace hkernel hobs)
    hExec hCut hPol

/-! ## 3. Negative controls: wrong label & mismatched post-memory rejected -/

/-- **Negative control 1 (wrong label)**: if `st.pre = c.start` and `c` satisfies
`PointwiseHwISAC` + `ReadsLatest`, then ANY `st.post` differing from the true replayed post-state
`{ c.post with mem := replayWrites c.trace.log c.trace.mem }` FAILS BOTH `Label st (some c)` and
`SailCycleV42 real st.pre st.post`. -/
theorem neg_wrong_label_no_sail (real : Type) [SailReal real]
    {st : RunStep} {c : CycleObs}
    (hkind : st.kind = .cycle)
    (hpre : st.pre = c.start)
    (hisa : PointwiseHwISAC real c)
    (hRL : ReadsLatest c)
    (hne : st.post ≠ { c.post with mem := replayWrites c.trace.log c.trace.mem }) :
    ¬ Label st (some c) ∧ ¬ SailCycleV42 real st.pre st.post := by
  have htrue : SailCycleV42 real c.start
      { c.post with mem := replayWrites c.trace.log c.trace.mem } := by
    let stGood : RunStep :=
      ⟨st.n, st.env, .cycle, c.start, { c.post with mem := replayWrites c.trace.log c.trace.mem }⟩
    exact sailCycle_of_label_isa_readsLatest real (st := stGood) rfl ⟨c, rfl, rfl, rfl⟩ hisa hRL
  refine ⟨?_, ?_⟩
  · intro hlab
    unfold Label at hlab
    rw [hkind] at hlab
    obtain ⟨c', hcEq, _, hpost⟩ := hlab
    injection hcEq with hcEq
    subst c'
    exact hne hpost
  · intro hsail
    rw [hpre] at hsail
    unfold SailCycleV42 at hsail htrue
    rw [htrue] at hsail
    injection hsail with _ hEq
    exact hne hEq.symm

/-- **Negative control 2 (mismatched post-memory)**: if `st.pre = c.start` and
`st.post.mem ≠ replayWrites c.trace.log c.trace.mem`, then BOTH `Label st (some c)` and
`SailCycleV42 real st.pre st.post` fail (even if all registers match `c.post.regs`). -/
theorem neg_mismatched_postMem_no_sail (real : Type) [SailReal real]
    {st : RunStep} {c : CycleObs}
    (hkind : st.kind = .cycle)
    (hpre : st.pre = c.start)
    (hisa : PointwiseHwISAC real c)
    (hRL : ReadsLatest c)
    (hmemNe : st.post.mem ≠ replayWrites c.trace.log c.trace.mem) :
    ¬ Label st (some c) ∧ ¬ SailCycleV42 real st.pre st.post :=
  neg_wrong_label_no_sail real hkind hpre hisa hRL (fun hEq => hmemNe (congrArg (fun x : State => x.mem) hEq))

/-- **Negative control 3 (constructive witness of mismatched post-memory)**: for ANY cycle `c`
satisfying `PointwiseHwISAC real c ∧ ReadsLatest c`, flipping byte `0` of the replayed post-memory
yields an explicit `RunStep` `stBad` with `stBad.pre = c.start` and `stBad.post.regs = c.post.regs`
that fails BOTH `Label stBad (some c)` and `SailCycleV42 real stBad.pre stBad.post`. -/
theorem neg_mismatched_postMem_exists (real : Type) [SailReal real]
    (n : Nat) (env : Bool) {c : CycleObs}
    (hisa : PointwiseHwISAC real c) (hRL : ReadsLatest c) :
    ∃ stBad : RunStep,
      stBad.kind = .cycle ∧ stBad.pre = c.start ∧ stBad.post.regs = c.post.regs ∧
      stBad.post.mem ≠ replayWrites c.trace.log c.trace.mem ∧
      ¬ Label stBad (some c) ∧ ¬ SailCycleV42 real stBad.pre stBad.post := by
  let mGood := replayWrites c.trace.log c.trace.mem
  let bBad : BitVec 8 := match mGood.get? 0 with
    | none => 0#8
    | some b => b ^^^ 1#8
  let mBad := mGood.insert 0 bBad
  have hmemNe : mBad ≠ mGood := by
    intro hEq
    have h0 := congrArg (fun m : Mem => m.get? 0) hEq
    simp only [mBad, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
      beq_self_eq_true, ↓reduceIte] at h0
    cases hm : mGood[0]? with
    | none =>
      rw [hm] at h0
      cases h0
    | some b =>
      simp only [bBad, Std.ExtHashMap.get?_eq_getElem?, hm] at h0
      injection h0 with hb
      have hbit := congrArg (fun x : BitVec 8 => x.getLsbD 0) hb
      simp at hbit
  let stBad : RunStep := ⟨n, env, .cycle, c.start, { c.post with mem := mBad }⟩
  have hneg := neg_mismatched_postMem_no_sail real (st := stBad) rfl rfl hisa hRL hmemNe
  exact ⟨stBad, rfl, rfl, rfl, hmemNe, hneg.1, hneg.2⟩

end OSWitness.Standard.SealStep
end
