/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.NoResidualFacts

public section
namespace OSWitness.Standard.NoResidualSample
open OSWitness.Machine OSWitness.Deploy OSWitness.Deploy.NoResidual
open IsaWitness.ModelIface.Model (AccessDescriptor)
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

/-- IW adds a dirty-update residual only on an alignment fault. The fetch
expression always uses aligned access. This does not assert HWAFDBM. -/
theorem alignedNoDirty (c : Cfg) (s : State) (acc : AccessDescriptor) :
    Residual.dbUpdateOnFault ∉
      (translate c (memOf s) (accessOf acc true) s.regs._PC).residuals := by
  unfold translate
  split
  · simp
  · dsimp only
    split
    · simp
    · simp [accessOf]

end OSWitness.Standard.NoResidualSample
end
