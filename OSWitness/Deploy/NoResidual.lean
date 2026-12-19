/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.RunHistory
public import OSWitness.Machine.Views
public import IsaWitness.Arch.Export.UserMachine

@[expose] public noncomputable section
namespace OSWitness.Deploy.NoResidual
open OSWitness.Machine
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false

/-- Raw selection by thread, occurrence and instruction address. The caller
owes attribution to this execution and complete coverage of fetch attempts,
including after kernel returns and during changes to user mappings. -/
structure Inputs where
  selected : Nat → RunPoint → VA → Prop

/-- Use the current instruction fetch descriptor and translation configuration.
Fault alternatives are included. No result is required to name a physical byte. -/
def AtFetch (s : State) : Prop :=
  ∃ c acc, cfgAt s s.regs._PC = some c ∧ ifetchAcc s = some acc ∧
    (translate c (memOf s) (accessOf acc true) s.regs._PC).residuals = []

/-- A nonempty selection must name existing states at their own PCs.
The supplied history covers launch, boundaries and intermediate states.
Its completeness and the independent hardware update policy remain OPEN. -/
def Holds (h : RunHistory) (input : Inputs) : Prop :=
  (∃ tid pos va, input.selected tid pos va) ∧
  (∀ tid pos va, input.selected tid pos va →
    ∃ s, h.atPoint tid pos = some s ∧ s.regs._PC = va) ∧
  h.Throughout fun tid pos s => input.selected tid pos s.regs._PC → AtFetch s

end OSWitness.Deploy.NoResidual
end
