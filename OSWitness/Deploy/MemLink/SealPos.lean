/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.Interface
@[expose] public noncomputable section
namespace OSWitness.Deploy.MemLink
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.MemLink
set_option autoImplicit false

/-- `n` is the first recorded cycle of `x` that starts at `r`. -/
def FirstAt (P : CycleProj) (r : VA) (x : RealRun) (n : Nat) : Prop :=
  (∃ c, P.obs x n = some c ∧ c.pc = r) ∧ ∀ m < n, ∀ c, P.obs x m = some c → c.pc ≠ r

/-- The first recorded cycle of `x` that starts at `r` (e.g. the seal routine's return), if any.
There is at most one first such cycle, so this is a function of the run. -/
def sealPos (P : CycleProj) (r : VA) (x : RealRun) : Option Nat :=
  open Classical in
  if h : ∃ n, FirstAt P r x n then some (Classical.choose h) else none

/-- `sealPos` is one position (`sealPos_unique`). -/
def SealPosUnique : Prop :=
  ∀ (P : CycleProj) (r : VA) (x : RealRun) (n m : Nat),
    sealPos P r x = some n → sealPos P r x = some m → n = m

/-- `sealPos` is the first recorded cycle at `r` (`sealPos_spec`). -/
def SealPosSpec : Prop :=
  ∀ (P : CycleProj) (r : VA) (x : RealRun) (n : Nat), sealPos P r x = some n → FirstAt P r x n

end OSWitness.Deploy.MemLink
end
