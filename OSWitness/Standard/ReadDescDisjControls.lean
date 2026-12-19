/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.ReadDescDisjEndpoint
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

public section
namespace OSWitness.Standard.ReadDescDisj
open OSWitness.Deploy OSWitness.Deploy.ReadDescDisj
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Export.UserMappedPage
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
noncomputable section

private def sample (gap : State) : RunHistory where
  run := {
    init := start.mem
    start := fun t => if t = 0 then some start else none
    states := fun t => if t = 0 then [start] else []
    output := ([], []) }
  between t n := if t = 0 ∧ n = 0 then [gap] else []

private def selected : Inputs where
  readable _ _ x := x = 15
  walk _ _ y := y = 4096

private theorem stable : Holds (sample start) selected := by
  constructor
  · intro t n hn
    exact ite_eq_right fun eq => Nat.not_lt_zero _ (eq.2 ▸ hn)
  · intro t p s hs
    suffices s = start by subst s; exact endpoint.1
    cases p with
    | start => simp [RunHistory.atPoint, sample] at hs; exact hs.2.symm
    | boundary i =>
      have hm := List.mem_of_getElem? hs
      simp [sample] at hm
      exact hm.2
    | intermediate n i =>
      have hm : s ∈ (sample start).between t n := List.mem_of_getElem? hs
      simp only [sample] at hm
      split at hm
      · exact List.mem_singleton.mp hm
      · contradiction

/-- Redirect VA page zero into the last translation table. Byte 15
now aliases offset 7 of the descriptor for the next, unmapped page. -/
private def middle : State :=
  { start with mem := (start.mem.insert 12289 0x37).insert 12290 0 }
private theorem middleMem : memOf middle =
    fun a => if 12290 = a then 0 else if 12289 = a then 0x37 else (lookup a).getD 0 := by
  funext a
  simp only [middle, memOf, Std.ExtHashMap.getD_eq_getD_getElem?,
    Std.ExtHashMap.getElem?_insert, beq_iff_eq, ← start_get, Std.ExtHashMap.get?_eq_getElem?]
  split <;> first | rfl | split <;> rfl

private theorem gapRead : el0ReadPA? middle 15 = some 12303 := by
  unfold el0ReadPA?
  rw [middleMem]
  decide +kernel

private def checkFault (r : Result) : Bool :=
  match r.alts with
  | [⟨.fault .translation 3, none⟩] => r.reads.contains 12296
  | _ => false

private theorem checked (r : Result) (ht : checkFault r = true) :
    12296 ∈ r.reads ∧ r.alts = [⟨.fault .translation 3, none⟩] := by
  unfold checkFault at ht
  split at ht
  · exact ⟨List.contains_iff_mem.mp ht, by assumption⟩
  · contradiction

private theorem gapWalk :
    ∃ c, cfgAt middle 4096 = some c ∧
      12296 ∈ (translate c (memOf middle) ⟨true,false,false,true⟩ 4096).reads ∧
      (translate c (memOf middle) ⟨true,false,false,true⟩ 4096).alts =
        [⟨.fault .translation 3, none⟩] := by
  have eq : (cfgAt middle 4096).map (fun c =>
      checkFault (translate c (memOf middle) ⟨true,false,false,true⟩ 4096)) = some true := by
    rw [middleMem]
    decide +kernel
  obtain ⟨c,hc,ht⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨c,hc,checked _ ht⟩

/-- Two synthetic histories agree at launch and exit and use the same
nonempty selections. Only the intermediate remap exposes the last byte
of a descriptor read by a faulting fetch at another VA. This exercises
the selected relation, without asserting complete deployment coverage. -/
theorem transient :
    ∃ (good bad : RunHistory) (raw : Inputs) (s gap : State) (c : Cfg),
      good.run = bad.run ∧ good.run.start 0 = some s ∧ good.run.states 0 = [s] ∧
      good.between 0 0 = [s] ∧ bad.between 0 0 = [gap] ∧
      raw.readable 0 (.intermediate 0 0) 15 ∧ raw.walk 0 (.intermediate 0 0) 4096 ∧
      el0ReadPA? s 15 = some 131087 ∧ el0ReadPA? gap 15 = some (12296 + 7) ∧
      (∃ d, cfgAt s 4096 = some d ∧
        12296 ∈ (translate d (memOf s) ⟨true,false,false,true⟩ 4096).reads) ∧
      cfgAt gap 4096 = some c ∧
      12296 ∈ (translate c (memOf gap) ⟨true,false,false,true⟩ 4096).reads ∧
      (translate c (memOf gap) ⟨true,false,false,true⟩ 4096).alts =
        [⟨.fault .translation 3, none⟩] ∧
      Holds good raw ∧ ¬ Holds bad raw := by
  obtain ⟨c,cfg,desc,fault⟩ := gapWalk
  refine ⟨sample start, sample middle, selected, start, middle, c, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, endpoint.2.1, gapRead, endpoint.2.2, cfg, desc, fault, stable, ?_⟩
  exact reject (t := 0) (p := .intermediate 0 0) (x := 15) (i := 7)
    rfl rfl rfl cfg desc (by decide) gapRead

end
end OSWitness.Standard.ReadDescDisj
end
