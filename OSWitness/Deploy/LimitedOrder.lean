/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Interface
public import OSWitness.Machine.MultiCore

/-!
# No limited ordering region is switched on (`NO-LOREGION`)

`LDLAR` and `STLLR` order like `LDAR` and `STLR` if no limited ordering region is switched on (Arm ARM M.c, B2.4.3.1).
If one is, such an access to an address in a region orders only accesses to the same region. The memory events of the Arm
model carry the same mark for both pairs, so a theorem that counts on this order needs the condition `Holds` below.

NO THEOREM USES THIS CONDITION YET. For one thread the order makes no difference. For several threads,
`OSContract.CycleGuarantee` and `RunStep.syncAt` still use the narrower notion `Machine.SyncAccessAt`: there `LDLAR` and
`STLLR` don't count, also where this condition holds. If they are to count, both have to take `OrdersLikeSync` together.

IT IS AN ASSUMPTION. A program can't check it: Linux doesn't show the register `LORC_EL1` to a program, and it hides the
field that says whether the processor has such regions, so a 0 there means nothing. The evidence is the source of Linux
(row `D-NO-LOREGION` in `deploy/hosts/gb10/premises.tsv`).
-/

@[expose] public section
namespace OSWitness.Deploy.LimitedOrder
open IsaWitness.Std (State)
open Sail.ConcurrencyInterfaceV1 (Event)
set_option autoImplicit false

/-- LDLAR, LDLARB, LDLARH, STLLR, STLLRB and STLLRH: the words of `ldarStlrClass` with bit 15 clear. -/
def limitedClass (w : BitVec 32) : Prop := w &&& 0x3FBFFC00#32 = 0x089F7C00#32
instance (w : BitVec 32) : Decidable (limitedClass w) :=
  inferInstanceAs (Decidable (w &&& 0x3FBFFC00#32 = 0x089F7C00#32))

/-- This core matches no access to a limited ordering region: it doesn't have them, or `LORC_EL1.EN` is 0.
`FEAT_LOR_IMPLEMENTED` is the feature of the core, not what a program reads in ID_AA64MMFR1_EL1. A 0 there doesn't show that
the core has no regions. -/
def Off (s : State) : Prop := ArmFull.Register.FEAT_LOR_IMPLEMENTED.get s.regs = false ∨ (ArmFull.Register.LORC_EL1.get s.regs).extractLsb' 0 1 = 0#1

/-- One of the program's instruction words is LDLAR or STLLR. A test that the kernel can run on the list of words. -/
def needed (words : List (BitVec 32)) : Bool := words.any fun w => w &&& 0x3FBFFC00#32 == 0x089F7C00#32

/-- NO-LOREGION. If the program has such an instruction, no limited ordering region is on in any state from which a core runs one of
its instructions. `words` are all words that any of its threads can run, libraries included. A program without such a word owes
nothing here. PART OF THE CONDITION, and not proved here: that `words` and `starts` are complete. A list that leaves out a word
or a state makes `Holds` say less than its name. -/
def Holds (words : List (BitVec 32)) (starts : State → Prop) : Prop := needed words = true → ∀ s, starts s → Off s

/-- What the condition is for: an access that orders like LDAR or STLR. One that `Machine.SyncAccessAt` counts, or one by
LDLAR or STLLR where no region is on. Used by no definition yet. `OSContract.CycleGuarantee` and `RunStep.syncAt` still use
the narrower one: there LDLAR and STLLR don't count, also where this condition holds. -/
def OrdersLikeSync (s : State) (e : Event) : Prop :=
  OSWitness.Machine.isSyncAccess e ∧ ∃ w, IsaWitness.Std.AccessEvent.instrWord s = some w ∧
    (OSWitness.Machine.ldarStlrClass w ∨ limitedClass w ∧ Off s)

end OSWitness.Deploy.LimitedOrder
end
