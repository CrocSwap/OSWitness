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

/-- One environment step of the view: a named effect that keeps the registers and the saved
registers, or an interrupt becomes pending. -/
def EnvMove (tid : O.Tid) (ka : O.K) (s : State) (kb : O.K) (t : State) : Prop :=
  (D.envEffects ka tid (userSide s) kb (userSide t) ∧
    t.regs = s.regs ∧ O.threads.saved kb tid = O.threads.saved ka tid) ∨
  (kb = ka ∧ Arrives s t)

/-- An environment step in front of a chain. -/
theorem EnvMove.cons {O : OSContract} {D : DeploymentConstraints O} {tid : O.Tid}
    {k k₁ k' : O.K} {s q q' p : State} (same : SameRM s q) (h : EnvMove O D tid k q k₁ q')
    (tail : EnvChain O D tid k₁ q' k' p) : EnvChain O D tid k s k' p := by
  rcases h with ⟨eff, regs, saved⟩ | ⟨rfl, arr⟩
  · exact .env same eff regs saved tail
  · exact .arrive same arr tail

/-- One step of the run from kernel state `ka` to `kb`, as the view sees it. -/
def StepOK (tid : O.Tid) (ka kb : O.K) (st : RunStep) : Prop :=
  (st.env = true ∧ EnvMove O D tid ka st.pre kb st.post) ∨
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
