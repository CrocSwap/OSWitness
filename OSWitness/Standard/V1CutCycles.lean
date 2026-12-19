/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.Interface

/-! Enumerate the whole user cycles of a cut history. Entry cycles belong
to the atomic entry receipts. No assumption that RealRun determines logs. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false


open OSWitness.Deploy.MemLink
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge

abbrev Labels := Nat → Option CycleObs

def cycles : List RunStep → Labels → List CycleObs
  | [], _ => []
  | _ :: xs, f => (f 0).toList ++ cycles xs (fun i => f (i+1))

/-- Occurrence data. The replay equation is external here and does not
derive a Sail cycle or assert log coverage. -/
def Label (st : RunStep) (o : Option CycleObs) : Prop :=
  match st.kind with
  | .cycle => ∃ c, o = some c ∧ st.pre = c.start ∧
      st.post = {c.post with mem := replayWrites c.trace.log c.trace.mem}
  | .atomic .. => o = none

def Aligned (xs : List RunStep) (f : Labels) : Prop :=
  ∀ i a, xs[i]? = some a → Label a (f i)

variable {xs : List RunStep} {f : Labels} {a : RunStep} {i j : Nat} {c : CycleObs}

theorem Aligned.tail (h : Aligned (a :: xs) f) :
    Aligned xs (fun i => f (i+1)) :=
  fun i b hb => h (i+1) b hb

theorem Aligned.count (h : Aligned xs f) :
    (cycles xs f).length = cycleIdx xs xs.length := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    have hd := h 0 a rfl
    have eq := ih h.tail
    unfold Label at hd
    cases ha : a.kind <;> rw [ha] at hd
    · obtain ⟨c, hc, _⟩ := hd
      simp [cycles, hc, eq, cycleIdx, ha]
    · simp [cycles, hd, eq, cycleIdx, ha]

theorem Aligned.atCycle (h : Aligned xs f) (hit : xs[i]? = some a) (ha : a.kind = .cycle) :
    (cycles xs f)[cycleIdx xs i]? = f i := by
  induction xs generalizing f i with
  | nil => simp at hit
  | cons b xs ih =>
    have hd := h 0 b rfl
    unfold Label at hd
    cases i with
    | zero =>
      have e : b = a := Option.some.inj hit
      subst b
      rw [ha] at hd
      obtain ⟨c, hc, _⟩ := hd
      simp [cycles, cycleIdx, hc]
    | succ i =>
      have eq := ih h.tail (i := i) hit
      cases hb : b.kind <;> rw [hb] at hd
      · obtain ⟨c, hc, _⟩ := hd
        simpa [cycles, hc, cycleIdx, hb] using eq
      · simpa [cycles, hd, cycleIdx, hb] using eq

theorem Aligned.source (h : Aligned xs f) (hit : (cycles xs f)[j]? = some c) :
    ∃ i a, xs[i]? = some a ∧ a.kind = .cycle ∧ cycleIdx xs i = j ∧ f i = some c := by
  induction xs generalizing f j with
  | nil => simp [cycles] at hit
  | cons b xs ih =>
    have hd := h 0 b rfl
    unfold Label at hd
    cases hb : b.kind <;> rw [hb] at hd
    · obtain ⟨d, he, _⟩ := hd
      cases j with
      | zero =>
        simp [cycles, he] at hit
        exact ⟨0, b, rfl, hb, rfl, he.trans (congrArg some hit)⟩
      | succ j =>
        simp [cycles, he] at hit
        obtain ⟨i, a, ha, hc, hi, hf⟩ := ih h.tail hit
        exact ⟨i+1, a, ha, hc, by simp [cycleIdx, hb] at hi ⊢; exact hi, hf⟩
    · simp [cycles, hd] at hit
      obtain ⟨i, a, ha, hc, hi, hf⟩ := ih h.tail hit
      exact ⟨i+1, a, ha, hc, by simpa [cycleIdx, hb] using hi, hf⟩

theorem Aligned.endOfList (h : Aligned xs f) (le : cycleIdx xs xs.length ≤ j) :
    (cycles xs f)[j]? = none :=
  List.getElem?_eq_none (h.count ▸ le)

/-- Erasure to a shared projection is possible precisely when every
history for the same x gives the same list (including its length). -/
theorem projection_iff (R : RealRun → List CycleObs → Prop) :
    (∃ P : CycleProj, ∀ x cs, R x cs → ∀ j, P.obs x j = cs[j]?) ↔
    ∀ x cs ds, R x cs → R x ds → cs = ds := by
  classical
  constructor
  · rintro ⟨P, h⟩ x cs ds hc hd
    exact List.ext_getElem? fun j => (h x cs hc j).symm.trans (h x ds hd j)
  · intro h
    let pick := fun x => if e : ∃ cs, R x cs then e.choose else []
    refine ⟨⟨fun x j => (pick x)[j]?⟩, ?_⟩
    intro x cs hc j
    have ex : ∃ ds, R x ds := ⟨cs, hc⟩
    have eq : pick x = cs := by
      unfold pick
      simp only [dite_eq_left ex]
      exact h x _ _ ex.choose_spec hc
    exact congrArg (fun ds : List CycleObs => ds[j]?) eq

/-- Substitute the ordered history at the given offset, leaving launch,
choice of offset and any first-cycle requirement to the consumer. -/
theorem Aligned.recorded {P : CycleProj} {x : RealRun} {n : Nat}
    (h : Aligned xs f) (proj : ∀ j, P.obs x (n+j) = (cycles xs f)[j]?)
    (hit : xs[i]? = some a) (ha : a.kind = .cycle) :
    RecordedFrom P x n xs i a := by
  have lab := h i a hit
  rw [Label, ha] at lab
  obtain ⟨d, hd, hp⟩ := lab
  exact ⟨d, (proj _).trans ((h.atCycle hit ha).trans hd), hp⟩

theorem Aligned.recordedRun {O : OSContract} {real : Type} [SailReal real]
    {D : DeploymentConstraints O} {tidOf : Nat → O.Tid} {main : Nat} {x : RealRun}
    {k : O.K} {ks : List O.K} {P : CycleProj}
    (h : Aligned xs f) (proj : ∀ j, P.obs x j = (cycles xs f)[j]?)
    (run : SeqRunKV0 O real D tidOf main x k xs ks) :
    SeqRunKWith O real D tidOf (Recorded P x) main x k xs ks := by
  obtain ⟨len, first, ⟨steps, rest⟩, other⟩ := run
  refine ⟨len, first, ⟨?_, rest⟩, other⟩
  intro i a hit
  have hs := steps i a hit
  cases ha : a.kind <;> rw [ha] at hs
  · have hr := h.recorded (P := P) (x := x) (n := 0)
      (fun j => by rw [Nat.zero_add]; exact proj j) hit ha
    rw [RecordedFrom, Nat.zero_add] at hr
    exact ⟨hs.1, hr⟩
  · exact hs

end OSWitness.Standard.V1ProcessFrame
end
