/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.State

@[expose] public noncomputable section
namespace OSWitness.Linux
namespace TableLaws
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

/-- The output, as `linuxExits` reads it: stdout and stderr objects and what was written.
`write`, `writev`, `ioctl` and the calls without a model that are marked as output change an output object (D4701). -/
def OutKept (k k' : LinuxK) : Prop :=
  k'.written = k.written ∧ k'.stdoutObj = k.stdoutObj ∧ k'.stderrObj = k.stderrObj

/-- The footprint registry (B5 `FootprintsByCalls`): calls never change it. -/
def OwnerKept (k k' : LinuxK) : Prop := k'.owner = k.owner ∧ k'.syncSet = k.syncSet

/-- A kernel post that keeps the regions, the output and the footprint registry. -/
def Tame (k k' : LinuxK) : Prop :=
  k'.regions = k.regions ∧ k'.written = k.written ∧ k'.stdoutObj = k.stdoutObj ∧
    k'.stderrObj = k.stderrObj ∧ k'.owner = k.owner ∧ k'.syncSet = k.syncSet

/-- What each row's completed results satisfy. `out = true` marks an output call. -/
def RowGood (out : Bool) (row : CallRow LinuxK Nat) : Prop :=
  ∀ i e u', row i (.done e u') →
    e.FramedSsbs i.user u' ∧ space.RegionsConfined i.k e ∧ (out = false → OutKept i.k e.k') ∧
      OwnerKept i.k e.k'

end TableLaws
end OSWitness.Linux
end
