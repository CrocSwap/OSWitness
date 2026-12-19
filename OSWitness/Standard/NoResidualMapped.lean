/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.NoResidualFacts
public import OSWitness.Standard.NoResidualSamples

public section
namespace OSWitness.Standard.NoResidualSample
open OSWitness.Machine OSWitness.Deploy OSWitness.Deploy.NoResidual
open IsaWitness.ModelIface.Step.Export.UserMappedPage
open IsaWitness.ModelIface.Model (AccessDescriptor)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

theorem mapped : AtFetch start ∧
    ∃ a ∈ (translate config (memOf start) (accessOf request true) start.regs._PC).alts,
      ∃ attrs ng gp, a.outcome = .ok 0x20000 attrs ng gp := by
  have hpc : start.regs._PC = 0#64 := rfl
  constructor
  · refine ⟨config,request,rfl,rfl,?_⟩
    rw [hpc,start_mem]
    decide +kernel
  · rw [hpc,start_mem]
    let xs := (translate config (fun a => (lookup a).getD 0) (accessOf request true) 0#64).alts
    have hx : xs.any okAt = true := by unfold xs; decide +kernel
    obtain ⟨a,ha,ok⟩ := List.any_eq_true.mp hx
    refine ⟨a,ha,?_⟩
    unfold okAt at ok
    split at ok
    · rename_i pa attrs ng gp eq
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact ⟨attrs,ng,gp,by rw [eq,ok.1]⟩
    · contradiction

theorem accepted {middle resumed : State} (pm : middle.regs._PC = 0)
    (pr : resumed.regs._PC = 0) (hm : AtFetch middle) (hr : AtFetch resumed) :
    Holds (sample middle resumed) attempts := by
  refine ⟨⟨0,.start,0,rfl,rfl,.inl rfl⟩,?_,?_,?_⟩
  · rintro tid pos va ⟨rfl,rfl,hpos⟩
    rcases hpos with rfl | rfl | rfl | rfl
    · exact ⟨start,rfl,rfl⟩
    · exact ⟨middle,rfl,pm⟩
    · exact ⟨resumed,rfl,pr⟩
    · exact ⟨start,rfl,rfl⟩
  · intro tid n hn
    exact ite_eq_right fun he => Nat.not_lt_zero _ (he.2 ▸ hn)
  · rintro tid pos s hs ⟨rfl,_,hpos⟩
    rcases hpos with rfl | rfl | rfl | rfl
    · exact Option.some.inj (show some start = some s from hs) ▸ mapped.1
    · exact Option.some.inj (show some middle = some s from hs) ▸ hm
    · exact Option.some.inj (show some resumed = some s from hs) ▸ hr
    · exact Option.some.inj (show some start = some s from hs) ▸ mapped.1

theorem positive : Holds (sample start start) attempts :=
  accepted rfl rfl mapped.1 mapped.1

theorem wrongAddress :
    ¬ Holds (sample start start) ⟨fun tid pos va => tid = 0 ∧ pos = .start ∧ va = 4⟩ := by
  intro law
  have e := (noResidualPoint (tid := 0) (pos := .start) (va := 4)
    (s := start) law ⟨rfl,rfl,rfl⟩ rfl).1
  exact (by decide +kernel : start.regs._PC ≠ 4) e

end OSWitness.Standard.NoResidualSample
end
