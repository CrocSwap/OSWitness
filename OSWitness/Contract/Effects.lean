/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Contract.EffectsDefs
/-!
# Effect vocabulary (DESIGN §5 C2) and the frame rule. Definitions only.

A kernel event is read through the three views of the user side. The frame rule: an event leaves
unchanged every part of `userRegs` and `userMem` its clause does not name, and changes `userMap`
only in the ranges its clause names, up to hardware AF/DBM updates.
-/
@[expose] public noncomputable section
namespace OSWitness.Contract
open OSWitness.Machine
open IsaWitness.Std (State)
set_option autoImplicit false

theorem inBuffersT_of_inBuffers {bs : List Buffer} {va : VA} (h : InBuffers bs va) :
    InBuffersT bs va :=
  ⟨va, h, rfl⟩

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
