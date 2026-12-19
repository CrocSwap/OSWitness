/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.DeploymentProfile
public import OSWitness.Deploy.NormalLeafRead

@[expose] public section
namespace OSWitness.Deploy.NormalLeaf
open IsaWitness.Chip.GB10 (gb10)
set_option autoImplicit false

/-- Parsed CPU records from one endpoint. Preserve the number of processor
lines separately from the feature lines, and token order within each line.
OPEN: authentic procfs, faithful parsing and completeness of the CPU list. -/
structure CpuSample where
  processors : Nat
  features : List (List String)

/-- The checker rejects any feature token beginning with lowercase mte. -/
def CpuSample.check (s : CpuSample) : Bool :=
  s.processors == gb10.peCount && s.features.length == gb10.peCount &&
    s.features.all fun row => row.all fun token => !(token.toList.take 3 == ['m', 't', 'e'])

/-- After checking both counts independently, compare sets of token lists.
The checker normalizes whitespace and ignores duplicate rows and CPU order. -/
def cpuSamples (pre finish : Option CpuSample) : Bool :=
  match pre, finish with
  | some a, some b =>
    a.check && b.check && a.features.all b.features.contains && b.features.all a.features.contains
  | _, _ => false

structure Inputs where
  selected : Selection
  pre : Option CpuSample
  finish : Option CpuSample

/-- The CPU-specific part of the two endpoint checks and an independent
run obligation. The common upload pin and boot check is supplied separately.
No endpoint establishes an interval or certifies an observed execution. -/
def Holds (h : RunHistory) (input : Inputs) : Prop :=
  cpuSamples input.pre input.finish = true ∧ Reads h input.selected

end OSWitness.Deploy.NormalLeaf
end
