/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1Step

@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)

/-- The number of `main`'s own (non-environment) steps before position `j` of `seq`. -/
def ownIdx (main : Nat) (seq : List RunStep) (j : Nat) : Nat :=
  ((seq.take j).filter fun st => st.n == main && !st.env).length

/-- View index `i` (state `b`) is run position `j`: step `j` is `main`'s `i`-th own step, its
post-state is `b`, and the view's record after it is the run's. -/
def ViewAt (main : Nat) (seq : List RunStep) (ks ks' : List O.K) (i : Nat) (b : State) : Prop :=
  ∃ j st, seq[j]? = some st ∧ st.n = main ∧ st.env = false ∧ st.post = b ∧
    ownIdx main seq j = i ∧ ks'[i + 1]? = ks[j + 1]?

/-- `OwnStep` whose environment chain `k, s ⇝ kp, p` satisfies `P k s kp p`. -/
def OwnStepP (P : O.K → State → O.K → State → Prop) (tid : O.Tid) (k : O.K) (s : State)
    (k' : O.K) (s' : State) : Prop :=
  ∃ kp p, EnvChain O D tid k s kp p ∧ P k s kp p ∧
    ((SailCycleV42 real p s' ∧ p.regs.PSTATE.EL = 0#2 ∧ s'.regs.PSTATE.EL = 0#2 ∧ k' = kp) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.resume s' tid k')) ∨
     (∃ t, EntryStep real p t ∧ O.Event p t kp tid (.block k') ∧ s' = t) ∨
     (p.regs.PSTATE.EL ≠ 0#2 ∧ ∃ r, O.threads.saved kp tid = some r ∧
       ((∃ r', WakeRegs r r' ∧
          O.ReturnAs ⟨r', (userSide p).map, (userSide p).mem⟩ kp tid (.resume s' tid k')) ∨
        (s' = p ∧ k' = kp))))

/-- Positions `[j0, j)` of `seq` are environment steps. -/
def EnvSeg (seq : List RunStep) (j0 j : Nat) : Prop :=
  j0 ≤ j ∧ ∀ (m : Nat) (st : RunStep), j0 ≤ m → m < j → seq[m]? = some st → st.env = true

end OSWitness.Standard
end
