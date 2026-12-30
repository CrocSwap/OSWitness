/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.LimitedOrder
public import IsaWitness.Release.CyclePremises.Ldr

/-!
# Facts about `LimitedOrder.Holds`

A program without `LDLAR` and `STLLR` owes nothing (`free`, `plain`), and for it `OrdersLikeSync` says the same as
`Machine.SyncAccessAt` (`same`). The condition can hold (`sat`) and can fail (`fal`). `joint`: a state for which IsaWitness
proves all premises of one cycle meets it. The core of that state has no FEAT_LOR, and its instruction is not `LDLAR`.
-/

public section
namespace OSWitness.Deploy.LimitedOrder
open IsaWitness.Std (State)
open Sail.ConcurrencyInterfaceV1 (Event)
set_option autoImplicit false

/-- The two classes have no word in common. -/
theorem apart {w : BitVec 32} (h : limitedClass w) : ¬ OSWitness.Machine.ldarStlrClass w := by
  intro k
  unfold limitedClass at h
  unfold OSWitness.Machine.ldarStlrClass IsaWitness.Std.AccessEvent.ldarStlrClass at k
  rw [h] at k
  exact absurd k (by decide)

/-- LDLAR X0,[X0]; STLLR X0,[X0]; LDLARB; STLLRH; LDLAR W2,[X3]; not LDAR, STLR, LDAXR, LDXR. -/
theorem words : limitedClass 0xC8DF7C00#32 ∧ limitedClass 0xC89F7C00#32 ∧ limitedClass 0x08DF7C00#32 ∧
    limitedClass 0x489F7C00#32 ∧ limitedClass 0x88DF7C62#32 ∧ ¬ limitedClass 0xC8DFFC00#32 ∧
    ¬ limitedClass 0xC89FFC00#32 ∧ ¬ limitedClass 0xC85FFC00#32 ∧ ¬ limitedClass 0xC85F7C00#32 := by decide

theorem needed_iff {ws : List (BitVec 32)} : needed ws = true ↔ ∃ w ∈ ws, limitedClass w := by
  simp [needed, limitedClass]

/-- A program without the two instructions owes nothing. -/
theorem free {ws : List (BitVec 32)} (h : needed ws = false) (starts : State → Prop) : Holds ws starts :=
  fun n => absurd (h.symm.trans n) Bool.false_ne_true

/-- For such a program `OrdersLikeSync` says the same as `Machine.SyncAccessAt`: the class test is on the word at the program counter. -/
theorem same {ws : List (BitVec 32)} (h : needed ws = false) {s : State} {e : Event}
    (here : ∀ w, IsaWitness.Std.AccessEvent.instrWord s = some w → w ∈ ws) :
    OrdersLikeSync s e ↔ OSWitness.Machine.SyncAccessAt s e := by
  constructor
  · rintro ⟨a, w, r, c | ⟨c, _⟩⟩
    · exact ⟨a, w, r, c⟩
    · exact absurd (h.symm.trans (needed_iff.mpr ⟨w, here w r, c⟩)) Bool.false_ne_true
  · rintro ⟨a, w, r, c⟩
    exact ⟨a, w, r, .inl c⟩

/-- The state after Linux's `msr_s SYS_LORC_EL1, xzr`, on a core that HAS limited ordering regions. -/
def cleared (s : State) : State := { s with regs := ArmFull.Register.LORC_EL1.set 0#64 (ArmFull.Register.FEAT_LOR_IMPLEMENTED.set true s.regs) }
/-- The same core with a region switched on. -/
def on (s : State) : State := { s with regs := ArmFull.Register.LORC_EL1.set 1#64 (ArmFull.Register.FEAT_LOR_IMPLEMENTED.set true s.regs) }

theorem cleared_off (s : State) : Off (cleared s) := .inr rfl
theorem on_not_off (s : State) : ¬ Off (on s) := by
  rintro (h | h)
  · exact absurd (show true = false from h) (by decide)
  · exact absurd (show (1#64).extractLsb' 0 1 = 0#1 from h) (by decide)

theorem needs : needed [0xC8DF7C00#32] = true := by decide
/-- Real code without the two owes nothing, found by the kernel: LDAR X0,[X0]; ADD X0,X0,#1; STLR X0,[X1]; RET. -/
theorem plain (starts : State → Prop) : Holds [0xC8DFFC00#32, 0x91000400#32, 0xC89FFC20#32, 0xD65F03C0#32] starts :=
  free (by decide) starts

/-- The condition can hold for a program that has the instruction, on a core with the feature. Memory and every other register of the
two banks are as before. -/
theorem sat (s : State) :
    needed [0xC8DF7C00#32] = true ∧ Holds [0xC8DF7C00#32] (· = cleared s) ∧
    ArmFull.Register.FEAT_LOR_IMPLEMENTED.get (cleared s).regs = true ∧ (cleared s).mem = s.mem ∧
    (∀ k, k ≠ .LORC_EL1 → (cleared s).regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k) ∧
    (∀ k, k ≠ .FEAT_LOR_IMPLEMENTED → (cleared s).regs.bank_Bool k = s.regs.bank_Bool k) := by
  refine ⟨needs, ?_, rfl, rfl, ?_, ?_⟩
  · intro _ t e
    have e : t = cleared s := e
    rw [e]
    exact cleared_off s
  · intro k h
    exact ArmFull.Regs.ref_BitVec_64_get_set_ne 0#64 (ArmFull.Register.FEAT_LOR_IMPLEMENTED.set true s.regs) h
  · intro k h
    exact ArmFull.Regs.ref_Bool_get_set_ne true s.regs h

open IsaWitness.Release.Export.CyclePremises IsaWitness.Release.Instruction.Atomic.Synthetic IsaWitness.Std.Release
  IsaWitness.ModelIface.Step.Leak.L3A.Mapped in
/-- JOINT WITNESS: the machine state for which IsaWitness proves all premises of one cycle meets this condition, too,
in both ways: `LORC_EL1.EN` is 0, and that state's core doesn't have the feature. -/
theorem joint : Premises (stW ldrWord) config request ∧ Off (stW ldrWord) ∧
    (ArmFull.Register.LORC_EL1.get (stW ldrWord).regs).extractLsb' 0 1 = 0#1 ∧
    ArmFull.Register.FEAT_LOR_IMPLEMENTED.get (stW ldrWord).regs = false := ⟨premises_ldr, .inr rfl, rfl, rfl⟩

/-- It can fail: with a region on it is false. So it is a real condition. -/
theorem fal (s : State) : ¬ Holds [0xC8DF7C00#32] (· = on s) := fun h =>
  on_not_off s (h needs (on s) rfl)

end OSWitness.Deploy.LimitedOrder
end
