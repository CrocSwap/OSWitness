/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.StatementsDefs
/-!
# Statements the Standard layer proves in Phase B (DESIGN §13 A-F7b item 7). Statements only.

`SeqViewSound` (D1678): under the two trusted premises (`ExecSingleThread`, `Trust`), every
execution has a sequential view of its one thread (`SeqViewV1`). The view is over model states
whose user sides are the execution's. Each own step is: environment steps (`EnvChain`, each a named
effect that keeps the registers), then one EL0 Sail cycle, or one kernel event that resumes or
blocks the thread. After the last own step, the environment steps end in a kernel state whose
output is the execution's. This is what makes the per-thread contract reasoning sound.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- `SeqViewV1Data` gives the v1 sequential view (for a trusted view strengthening stated on its
data, e.g. the card's `TrustV`, Doug 16:28Z). -/
theorem seqViewV1_of_data {main : Nat} {x : RealRun} {k0 : O.K} {ys : List State} {ks : List O.K}
    (h : SeqViewV1Data O real D tidOf main x k0 ys ks) : SeqViewV1 O real D tidOf main x :=
  ⟨k0, ys, ks, h⟩

end OSWitness.Standard
end
