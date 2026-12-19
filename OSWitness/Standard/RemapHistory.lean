/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MappingFacts
public import OSWitness.Standard.RemapEdit

public section
namespace OSWitness.Standard
open OSWitness.Deploy OSWitness.Deploy.Mapping OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

/-- An accessible intermediate byte cannot disappear from the view, even
when both adjacent observations are valid. -/
theorem remapRequiresMatch {c : Mapping.Contract} {h : RunHistory} {tid n i : Nat}
    {s : State} {va : VA} (ok : Holds c h) (step : (h.between tid n)[i]? = some s)
    (foot : c.foot va) (access : (observe s va).Accessible) :
    ∃ e, c.view tid (.intermediate n i) va = some e ∧ (observe s va).Matches e :=
  ok.intermediate step va foot access

private def sample (a gap b : State) : RunHistory where
  run := {
    init := a.mem
    start := fun t => if t = 0 then some a else none
    states := fun t => if t = 0 then [b] else []
    output := ([], []) }
  between t n := if t = 0 ∧ n = 0 then [gap,b] else []

private def expected (v : VA) (e : Expected) : Mapping.Contract where
  foot := fun x => x = v
  view := fun _ _ _ => some e

/-- Conditional history witness. The initial translation, fault and restored
translation are state-level obligations. No equality of frames is needed. -/
theorem remapHistory {a gap b : State} {v : VA} {e : Expected}
    (live : (observe a v).Accessible) (before : (observe a v).Matches e)
    (missing : ¬ (observe gap v).Accessible)
    (restored : (observe b v).Accessible) (after : (observe b v).Matches e) :
    ∃ c h, Holds c h ∧ h.run.start 0 = some a ∧ h.between 0 0 = [gap,b] ∧
      h.run.states 0 = [b] ∧ c.foot v ∧ c.view 0 .start v = some e ∧
      (observe b v).Accessible := by
  refine ⟨expected v e, sample a gap b, ?_, rfl, rfl, rfl, rfl, rfl, restored⟩
  refine ⟨⟨0, a, v, rfl, rfl, live⟩, ?_, ?_⟩
  · intro t n hn
    exact ite_eq_right fun eq => (Nat.not_lt_zero _ (eq.2 ▸ hn))
  · intro t pos s hs x hx ha
    change x = v at hx
    subst x
    refine ⟨e, rfl, ?_⟩
    cases pos with
    | start =>
      simp [RunHistory.atPoint, sample] at hs
      exact hs.2 ▸ before
    | boundary i =>
      have mem := List.mem_of_getElem? hs
      simp [sample] at mem
      exact mem.2.symm ▸ after
    | intermediate n i =>
      have mem : s ∈ (sample a gap b).between t n := List.mem_of_getElem? hs
      simp only [sample] at mem
      split at mem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact (missing ha).elim
        · exact after
      · contradiction

private theorem altered {c : Mapping.Contract} {h : RunHistory} {gap b : State} {v : OSWitness.Machine.VA}
    (pos : h.between 0 0 = [gap,b]) (foot : c.foot v)
    (access : (observe b v).Accessible) {new : Option Expected}
    (bad : ∀ e, new = some e → ¬ (observe b v).Matches e) :
    ¬ Holds (editRemap c new) h := by
  intro ok
  have atB : (h.between 0 0)[1]? = some b := by rw [pos]; rfl
  obtain ⟨e, hv, hm⟩ := remapRequiresMatch ok atB (va := v) foot access
  exact bad e hv hm
theorem remapMissingOrWrong {c : Mapping.Contract} {h : RunHistory} {gap b : State}
    {v : OSWitness.Machine.VA} {e : Expected} (pos : h.between 0 0 = [gap,b])
    (foot : c.foot v) (access : (observe b v).Accessible) (valid : (observe b v).Matches e)
    (new : Expected) (wrong : new.byte ≠ e.byte ∨ new.perms ≠ e.perms) :
    ¬ Holds (editRemap c none) h ∧ ¬ Holds (editRemap c (some new)) h := by
  refine ⟨altered pos foot access (by intro e he; cases he), altered pos foot access ?_⟩
  rintro _ he hm
  cases he
  rcases wrong with ne|ne
  · apply ne
    rcases access with hr|hx
    · obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hr
      exact Option.some.inj ((hm.2.1 p hp).1.symm.trans (valid.2.1 p hp).1)
    · obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hx
      exact Option.some.inj ((hm.2.2 p hp).symm.trans (valid.2.2 p hp))
  · exact ne (hm.1.trans valid.1.symm)

end OSWitness.Standard
end
