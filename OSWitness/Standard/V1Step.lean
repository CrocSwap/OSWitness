/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.StatementsDefs

@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy
open IsaWitness.Std (State)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- One step of the run from kernel state `ka` to `kb`, as the view sees it. -/
def StepOK (tid : O.Tid) (ka kb : O.K) (st : RunStep) : Prop :=
  (st.env = true ∧ D.envEffects ka tid (userSide st.pre) kb (userSide st.post) ∧
    st.post.regs = st.pre.regs ∧ O.threads.saved kb tid = O.threads.saved ka tid) ∨
  (st.env = false ∧ ((SailCycleV42 real st.pre st.post ∧ st.pre.regs.PSTATE.EL = 0#2 ∧
      st.post.regs.PSTATE.EL = 0#2 ∧ kb = ka) ∨
    (∃ t, EntryStep real st.pre t ∧ O.Event st.pre t ka tid (.resume st.post tid kb)) ∨
    (∃ t, EntryStep real st.pre t ∧ O.Event st.pre t ka tid (.block kb) ∧ st.post = t) ∨
    (st.pre.regs.PSTATE.EL ≠ 0#2 ∧ ∃ r, O.threads.saved ka tid = some r ∧
      ((∃ r', WakeRegs r r' ∧ O.ReturnAs ⟨r', (userSide st.pre).map, (userSide st.pre).mem⟩
          ka tid (.resume st.post tid kb)) ∨
        (st.post = st.pre ∧ kb = ka)))))


end OSWitness.Standard
end
