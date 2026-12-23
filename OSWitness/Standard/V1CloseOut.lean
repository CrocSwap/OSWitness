/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
public import OSWitness.Contract.Resume

/-! D2656 close-out C1 · a blocked thread's saved registers across environment steps and
reparks. Between a block and the wake, a run of environment effects and arriving interrupts
(`EnvAtomicStep`, which keeps the thread's saved registers: D-NOPTRACE) and reparks (`ReparkStep`,
a pure stutter) leaves the saved registers of that thread unchanged, so the wake (`WakeStep`) reads
exactly the registers the record held after the block. Generic in the OS contract. -/
@[expose] public noncomputable section
namespace OSWitness.Deploy
open Sail OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- A step that keeps thread `t`'s saved registers: an environment effect or a repark of `t`. -/
def KeepsSaved (t : O.Tid) (k k' : O.K) (st : RunStep) : Prop :=
  tidOf st.n = t ∧ (EnvAtomicStep O D tidOf k k' st ∨ ReparkStep O tidOf k k' st)

variable {O D tidOf}

theorem KeepsSaved.saved {t : O.Tid} {k k' : O.K} {st : RunStep} (h : KeepsSaved O D tidOf t k k' st) :
    O.threads.saved k' t = O.threads.saved k t := by
  obtain ⟨rfl, h | h⟩ := h
  · rcases h with ⟨-, _, _, _, -, -, -, -, -, hs, -⟩ | ⟨-, rfl, -⟩
    · exact hs
    · rfl
  · obtain ⟨-, _, _, _, -, -, -, -, rfl, -⟩ := h
    rfl

/-- **C1.** Over records `ks` threaded through `seq`, if every step from `i` to `j` keeps thread
`t`'s saved registers, the record at `j` has the saved registers of the record at `i`. -/
theorem saved_across {seq : List RunStep} {ks : List O.K} (len : ks.length = seq.length + 1)
    {t : O.Tid} {i : Nat} :
    ∀ (d : Nat), i + d ≤ seq.length →
    (∀ m (st : RunStep) (k k' : O.K), i ≤ m → m < i + d → seq[m]? = some st → ks[m]? = some k →
      ks[m + 1]? = some k' → KeepsSaved O D tidOf t k k' st) →
    ∀ k k', ks[i]? = some k → ks[i + d]? = some k' → O.threads.saved k' t = O.threads.saved k t
  | 0, _, _, k, k', hk, hk' => by
    rw [Nat.add_zero, hk] at hk'
    cases hk'
    rfl
  | d + 1, hd, hstep, k, k', hk, hk' => by
    have hm : i + d < ks.length := by omega
    have hs : i + d < seq.length := by omega
    have ih := saved_across len d (by omega)
      (fun m st a b h1 h2 => hstep m st a b h1 (by omega)) k ks[i + d] hk
      (List.getElem?_eq_getElem hm)
    rw [← ih]
    exact (hstep (i + d) seq[i + d] ks[i + d] k' (by omega) (by omega)
      (List.getElem?_eq_getElem hs) (List.getElem?_eq_getElem hm)
      (by rw [Nat.add_assoc]; exact hk')).saved

/-- **C1, the wake.** A wake of thread `t` at `j`, after steps from `i` that keep `t`'s saved
registers, starts from the registers saved in the record at `i` (the record after the block). -/
theorem wake_reads_block {seq : List RunStep} {ks : List O.K} (len : ks.length = seq.length + 1)
    {t : O.Tid} {i d : Nat} (hd : i + d ≤ seq.length)
    (hstep : ∀ m (st : RunStep) (k k' : O.K), i ≤ m → m < i + d → seq[m]? = some st →
      ks[m]? = some k → ks[m + 1]? = some k' → KeepsSaved O D tidOf t k k' st)
    {k kj kw : O.K} {st : RunStep} (hk : ks[i]? = some k) (hkj : ks[i + d]? = some kj)
    (wake : WakeStep O tidOf kj kw st) (ht : tidOf st.n = t) :
    ∃ r r', O.threads.saved k t = some r ∧ WakeRegs r r' ∧
      O.ReturnAs ⟨r', (userSide st.pre).map, (userSide st.pre).mem⟩ kj t
        (.resume st.post t kw) := by
  obtain ⟨-, -, -, -, -, -, r, r', hr, hw, hret, -⟩ := wake
  rw [← saved_across len d hd hstep k kj hk hkj, ← ht]
  exact ⟨r, r', hr, hw, hret⟩

variable {real}

/-- **C2, atomics framing.** In a sequential run, an atomic step spawns nothing, every byte it
changes is in both its read and its write set, and every byte outside its write set is unchanged.
For each of the four atomic kinds (kernel event, wake, environment effect, repark). -/
theorem SeqRunK.atomic_frame {main : Nat} {x : RealRun} {k0 : O.K} {seq : List RunStep}
    {ks : List O.K} (h : SeqRunK O real D tidOf main x k0 seq ks) {i : Nat} {st : RunStep}
    {r w y : Nat → Prop} {sp : Option Nat} (hi : seq[i]? = some st)
    (hk : st.kind = .atomic r w y sp) :
    sp = none ∧ (∀ p, Changed st p → r p ∧ w p) ∧
      (∀ p, ¬ w p → st.post.mem[p]? = st.pre.mem[p]?) := by
  have hsc := h.2.2.1.1 i st hi
  simp only [hk] at hsc
  obtain ⟨⟨k, k', -, -, hstep⟩, hfr⟩ := hsc
  refine ⟨h.2.2.2.2.2.1 i st r w y sp hi hk, ?_, hfr⟩
  intro p hp
  rcases hstep with ⟨-, r', w', y', sp', hk', tt, -, -, hrw⟩ |
      ⟨-, r', w', y', hk', -, -, -, -, -, -, hr, hw, -⟩ |
      (⟨-, r', w', y', hk', -, -, -, -, -, hr, hw, -⟩ | ⟨-, -, arr, -⟩) |
      ⟨-, r', w', y', hk', -, -, -, -, hpost, -⟩
  · rw [hk] at hk'
    cases hk'
    dsimp only at hrw
    exact ⟨(hrw.1 p).2 (Or.inr hp), (hrw.2.1 p).2 (Or.inr hp)⟩
  · rw [hk] at hk'
    cases hk'
    exact ⟨(hr p).2 hp, (hw p).2 hp⟩
  · rw [hk] at hk'
    cases hk'
    exact ⟨(hr p).2 hp, (hw p).2 hp⟩
  · exact absurd (by obtain ⟨_, e⟩ := arr; rw [e]) hp
  · exact absurd (by rw [hpost]) hp

/-! ### C3 · core migration, the OSW side

OSW's records and raw actions carry no processing element: `SeqRunK`, `KernelStep` and the
cycle law say nothing about where an action ran. A deployment binds PEs through an assignment
`pe i` per raw action. Linux migrates a thread only inside the kernel, so two consecutive user
cycles run on one PE (`StaysInUser`). A chip fact needed per cycle (`OnPE`) then follows from the
PE of the run's first cycle when no atomic action intervenes (`onPE_of_allCycles`, the witness
case), and needs every reachable PE otherwise. -/

/-- The PE changes only at an atomic (kernel, wake, environment or repark) action. -/
def StaysInUser (seq : List RunStep) (pe : Nat → Nat) : Prop :=
  ∀ i a b, seq[i]? = some a → seq[i + 1]? = some b → a.kind = .cycle → b.kind = .cycle →
    pe (i + 1) = pe i

/-- Every cycle of `seq` runs on a PE satisfying `C`. -/
def OnPE (C : Nat → Prop) (seq : List RunStep) (pe : Nat → Nat) : Prop :=
  ∀ i a, seq[i]? = some a → a.kind = .cycle → C (pe i)

theorem onPE_of_all {C : Nat → Prop} {seq : List RunStep} {pe : Nat → Nat} (h : ∀ q, C q) :
    OnPE C seq pe := fun _ _ _ _ => h _

/-- **C3.** In a run of cycles only, a PE assignment that stays put in user mode is constant, so
a chip fact at the first cycle's PE holds at every cycle. -/
theorem onPE_of_allCycles {C : Nat → Prop} {seq : List RunStep} {pe : Nat → Nat}
    (all : ∀ (i : Nat) (a : RunStep), seq[i]? = some a → a.kind = .cycle) (stay : StaysInUser seq pe)
    (h0 : C (pe 0)) : OnPE C seq pe := by
  have const : ∀ i, i < seq.length → pe i = pe 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have ha := List.getElem?_eq_getElem (l := seq) (i := i) (by omega)
      have hb := List.getElem?_eq_getElem (l := seq) (i := i + 1) hi
      rw [stay i _ _ ha hb (all i _ ha) (all (i + 1) _ hb), ih (by omega)]
  intro i a ha _
  have hi : i < seq.length := (List.getElem?_eq_some_iff.mp ha).1
  rw [const i hi]
  exact h0

/-! ### C5 · the resume invariant at every return to EL0 in a run

The transfer itself is the contract law `ResumesNamed` (every event outcome `.resume r tid' k'`
satisfies `resumeInv r k' tid'`; Linux: `linuxOS_resumesNamed`) together with `returnAs_resume`
for a wake. Here it is read off a run: every kernel step that resumes and every wake leaves the
thread at a state satisfying the resume invariant of the next record. -/

/-- A kernel step resumes at a state satisfying the resume invariant, or blocks. -/
theorem KernelStep.resumeInv (RN : O.ResumesNamed) {k k' : O.K} {st : RunStep}
    (h : KernelStep O real tidOf k k' st) :
    O.resumeInv st.post k' (tidOf st.n) ∨
      ∃ t, O.Event st.pre t k (tidOf st.n) (.block k') ∧ st.post = t := by
  obtain ⟨-, _, _, _, _, -, t, -, hev | hb, -⟩ := h
  · exact .inl (RN _ _ _ _ _ _ _ hev)
  · exact .inr ⟨t, hb⟩

/-- A wake resumes at a state satisfying the resume invariant. -/
theorem WakeStep.resumeInv {k k' : O.K} {st : RunStep} (h : WakeStep O tidOf k k' st) :
    O.resumeInv st.post k' (tidOf st.n) := by
  obtain ⟨-, _, _, _, -, -, _, _, -, -, hret, -⟩ := h
  exact OSWitness.Contract.returnAs_resume hret

/-- **C5.** In a sequential run, every atomic action that is not a block, an environment
effect or a repark returns to EL0 at a state satisfying the resume invariant of its next record. -/
theorem SeqRunK.resumeInv (RN : O.ResumesNamed) {main : Nat} {x : RealRun} {k0 : O.K}
    {seq : List RunStep} {ks : List O.K} (h : SeqRunK O real D tidOf main x k0 seq ks)
    {i : Nat} {st : RunStep} {r w y : Nat → Prop} {sp : Option Nat} (hi : seq[i]? = some st)
    (hk : st.kind = .atomic r w y sp) :
    ∃ k k', ks[i]? = some k ∧ ks[i + 1]? = some k' ∧
      (O.resumeInv st.post k' (tidOf st.n) ∨
        (∃ t, O.Event st.pre t k (tidOf st.n) (.block k') ∧ st.post = t) ∨
        EnvAtomicStep O D tidOf k k' st ∨ ReparkStep O tidOf k k' st) := by
  have hsc := h.2.2.1.1 i st hi
  simp only [hk] at hsc
  obtain ⟨⟨k, k', hk0, hk1, hstep⟩, -⟩ := hsc
  refine ⟨k, k', hk0, hk1, ?_⟩
  rcases hstep with hs | hs | hs | hs
  · rcases hs.resumeInv RN with h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
  · exact .inl hs.resumeInv
  · exact .inr (.inr (.inl hs))
  · exact .inr (.inr (.inr hs))

end OSWitness.Deploy
end
