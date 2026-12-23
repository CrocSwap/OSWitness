/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Premise
import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.InstructionFacts.P.Model.LocFrame.Copy

/-!
# An arriving interrupt changes nothing the program sees

`Arrives s t` changes only the model's pending interrupt. The program's registers, its memory and
the translation of every address stay the same (`Arrives.userSide`), also after any number of
arrivals (`arrivals_userSide`). A step that also changes a program register is not an arrival
(`not_arrives_of_userRegs`).
-/
public section
namespace OSWitness.Deploy
open Sail OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.ArchFacts IsaWitness.ModelIface.Model
set_option autoImplicit false

variable {s t : State}

theorem Arrives.mem (h : Arrives s t) : t.mem = s.mem := by
  obtain ⟨_, rfl⟩ := h
  rfl

theorem Arrives.el (h : Arrives s t) : t.regs.PSTATE.EL = s.regs.PSTATE.EL := by
  obtain ⟨_, rfl⟩ := h
  rfl

theorem Arrives.userRegs (h : Arrives s t) : userRegs t = userRegs s := by
  obtain ⟨_, rfl⟩ := h
  rfl

/-- The pending interrupt is not a translation control. -/
theorem Arrives.cfgAt (h : Arrives s t) (va : BitVec 64) :
    IsaWitness.Std.Translate.cfgAt t va = IsaWitness.Std.Translate.cfgAt s va := by
  letI : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨i, rfl⟩ := h
  refine IsaWitness.Export.C2.cfgAtControlLocal s _ va ?_
  intro l hl
  have hall : translationControlLocs.all
      (fun l => !(Loc.bOption_InterruptID .__GIC_Pending).overlaps l) = true := by decide +kernel
  have hno : (Loc.bOption_InterruptID .__GIC_Pending).overlaps l = false := by
    simpa using List.all_eq_true.1 hall l hl
  have frame := _root_.IsaWitness.Std.Loc.copy_frame (.bOption_InterruptID .__GIC_Pending) l hno
    (ArmFull.Register.__GIC_Pending.set (some i) s.regs) s.regs
  have e : (Loc.bOption_InterruptID .__GIC_Pending).copy
      (ArmFull.Register.__GIC_Pending.set (some i) s.regs) s.regs =
      ArmFull.Register.__GIC_Pending.set (some i) s.regs := by
    simp [Loc.copy, ArmFull.Register.__GIC_Pending]
  rw [e] at frame
  exact frame l (by simp)

/-- The program sees the same registers, the same memory and the same mappings. -/
theorem Arrives.userSide (h : Arrives s t) : userSide t = userSide s := by
  have regs := h.userRegs
  have cfg := h.cfgAt
  have mem := h.mem
  have pm : memOf t = memOf s := by unfold memOf; rw [mem]
  have map : userMap t = userMap s := by
    funext va
    simp only [userMap, readTranslation, fetchTranslation,
      IsaWitness.Std.UserTranslation.readTranslation,
      IsaWitness.Std.UserTranslation.fetchTranslation, el0ReadPA?, el0Write?, el0FetchPA?, cfg, pm]
  have bytes : userMem t = userMem s := by
    funext va
    simp only [userMem, el0ReadByte?, cfg, pm, mem]
  unfold OSWitness.Contract.userSide
  rw [regs, map, bytes]

/-- Any number of arrivals in a row. -/
inductive Arrivals : State → State → Prop
  | none {a : State} : Arrivals a a
  | next {a b c : State} : Arrives a b → Arrivals b c → Arrivals a c

theorem arrivals_userSide (h : Arrivals s t) : userSide t = userSide s := by
  induction h with
  | none => rfl
  | next a _ ih => exact ih.trans a.userSide

/-- An interrupt can arrive in every state. -/
theorem arrives_any (s : State) (i : ArmFull.InterruptID) :
    Arrives s { s with regs := ArmFull.Register.__GIC_Pending.set (some i) s.regs } := ⟨i, rfl⟩

/-- Control: a step that also changes a program register is refused. -/
theorem not_arrives_of_userRegs (ne : OSWitness.Machine.userRegs t ≠ OSWitness.Machine.userRegs s) :
    ¬ Arrives s t := fun h => ne h.userRegs

end OSWitness.Deploy
end
