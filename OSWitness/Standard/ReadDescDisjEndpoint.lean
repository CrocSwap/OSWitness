/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.ReadDescDisjFacts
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

private theorem readBase (c : Cfg) (m : PhysMem) (acc : Access) (y : BitVec 64)
    (a : Nat) (ha : a ∈ (translate c m acc y).reads) :
    a ∈ (c.walkFrom m y 4 c.startLevel c.tableBase0 {}).1 := by
  unfold translate at ha
  split at ha
  · contradiction
  · generalize c.walkFrom m y 4 c.startLevel c.tableBase0 {} = r at *
    rcases r with ⟨reads, out⟩
    cases out with
    | error e => rcases e with ⟨k,l⟩; exact ha
    | ok w => rcases w with ⟨l,b,d,t⟩; exact ha
private theorem original :
    ∃ c, cfgAt start 4096 = some c ∧
      (c.walkFrom (memOf start) 4096 4 c.startLevel c.tableBase0 {}).1 =
        [0,4096,8192,12296] := by
  have eq : (cfgAt start 4096).map (fun c =>
      (c.walkFrom (memOf start) 4096 4 c.startLevel c.tableBase0 {}).1) =
      some [0,4096,8192,12296] := by
    rw [start_mem]
    decide +kernel
  exact Option.map_eq_some_iff.mp eq

private theorem endpointRead : el0ReadPA? start 15 = some 131087 := by
  unfold el0ReadPA?
  rw [start_mem]
  decide +kernel

private theorem safe : AtState start (fun x => x = 15) (fun y => y = 4096) := by
  rintro y rfl
  obtain ⟨c,hc,hw⟩ := original
  refine ⟨c,hc,?_⟩
  rintro x rfl pa hr acc a ha i hi
  have hm := readBase c _ acc _ a ha
  rw [hw] at hm
  have hp := Option.some.inj (hr.symm.trans endpointRead)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

/-- Successful EL0 read at VA 15 and an actual fetch walk at VA 4096
in the same mapped state. The selected bytes are disjoint for all accesses. -/
theorem endpoint :
    AtState start (fun x => x = 15) (fun y => y = 4096) ∧
    el0ReadPA? start 15 = some 131087 ∧
    ∃ c, cfgAt start 4096 = some c ∧
      12296 ∈ (translate c (memOf start) ⟨true,false,false,true⟩ 4096).reads := by
  have eq : (cfgAt start 4096).map (fun c =>
      (translate c (memOf start) ⟨true,false,false,true⟩ 4096).reads.contains 12296) =
      some true := by
    rw [start_mem]
    decide +kernel
  obtain ⟨c,hc,ht⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨safe, endpointRead, c, hc, List.contains_iff_mem.mp ht⟩

end
end OSWitness.Standard.ReadDescDisj
end
