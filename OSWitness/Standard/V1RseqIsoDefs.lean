/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.OSDefs

@[expose] public section
namespace OSWitness.Standard.V1RseqIso
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

/-- `k'` keeps the four fields of `k` that the rseq isolation fact reads. -/
def IsoFields (k k' : LinuxK) : Prop :=
  k'.rseqReg = k.rseqReg ∧ k'.regions = k.regions ∧ k'.syncSet = k.syncSet ∧ k'.owner = k.owner

/-- The outcome's `K`, if the thread resumes or blocks, keeps the fields of `k`. -/
def OutIso (k : LinuxK) : EventOutcome LinuxK Nat → Prop
  | .resume _ _ k' => IsoFields k k'
  | .block k' => IsoFields k k'
  | .terminal _ => True

end OSWitness.Standard.V1RseqIso
end
