/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.EffectsDefs
/-!
# Effect vocabulary and the frame rule: basic lemmas.

A kernel event is read through the three views of the user side. The frame rule (`FramedSsbs`/`Framed`): X0 (and
`ssbs` when `e.ssbs = some _`) may change in `userRegs`; `userMem` changes in `writes` and `userMap` in `mapEdits`,
there under every top byte. Elsewhere only residency changes, and in `userMap` the hardware's AF/DBM updates.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

theorem inBuffersT_of_inBuffers {bs : List Buffer} {va : VA} (h : InBuffers bs va) :
    InBuffersT bs va :=
  ⟨va, h, rfl⟩

theorem Buffer.containsT_of_contains {b : Buffer} {va : VA} (h : b.Contains va) : b.ContainsT va :=
  ⟨va, h, rfl⟩

theorem inBuffersT_single (b : Buffer) (va : VA) : InBuffersT [b] va ↔ b.ContainsT va := by
  simp [InBuffersT, InBuffers, Buffer.ContainsT]

theorem TagAlias.symm {v w : VA} (h : TagAlias v w) : TagAlias w v := Eq.symm h

theorem TagAlias.trans {u v w : VA} (h : TagAlias u v) (h' : TagAlias v w) : TagAlias u w := Eq.trans h h'

/-- The closure is closed: membership does not depend on the top byte. -/
theorem Buffer.ContainsT.alias {b : Buffer} {v w : VA} (h : b.ContainsT v) (a : TagAlias v w) :
    b.ContainsT w := let ⟨x, hx, hv⟩ := h; ⟨x, hx, hv.trans a⟩

theorem memConfinedT_of_memConfined {bs : List Buffer} {m m' : VA → Option (BitVec 8)}
    (h : MemConfined bs m m') : MemConfinedT bs m m' :=
  fun va hv => h va (fun h' => hv (inBuffersT_of_inBuffers h'))

theorem CallEffect.framed_framedSsbs {K : Type} {e : CallEffect K} {u u' : UserSide}
    (h : e.Framed u u') : e.FramedSsbs u u' := h.2

/-- Under the strict frame the registers are exactly `e.ret.regs u.regs`. -/
theorem CallEffect.framed_regs {K : Type} {e : CallEffect K} {u u' : UserSide}
    (h : e.Framed u u') : u'.regs = e.ret.regs u.regs := by
  obtain ⟨hs, hr, -⟩ := h
  rw [hr, hs]; rfl

end OSWitness.Contract
end
