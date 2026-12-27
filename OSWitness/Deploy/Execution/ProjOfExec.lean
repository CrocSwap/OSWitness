/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Proof.ProjOfExec
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import OSWitness.Deploy.Execution.PremisesApi

@[expose] public noncomputable section

/-! # User Lane L1: `projRegs_of_execForm` and `svc_no_retry` -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.S3V2.SeeRetryInv

open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Cycle.Proof.User
namespace OSWitness.Deploy.Execution.Proof
set_option autoImplicit false

/-- An SVC cycle never enters `NoTargetRetryV2` (SVC does not raise `SEE`). -/
theorem svc_no_retry [IsaWitness.ModelIface.Step.UserSvc.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {canon inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {svcW : FormWitness Form.svc_aarch64_instrs_system_exceptions_runtime_svc}
    (hSvcCanon : canon Form.svc_aarch64_instrs_system_exceptions_runtime_svc = some svcW)
    (hP : PrimNoSee)
    (hSvcNoSee : ∀ (cs : Case svcW.spec.Fields), cs ∈ svcW.spec.cases →
      ∀ x, IsaWitness.Cycle.Proof.S3V2.SeeRetryInv.Prog.NoSee (cs.prog real x))
    (hSvcDraws : ∀ (cs : Case svcW.spec.Fields), cs ∈ svcW.spec.cases →
      ∀ x, (cs.prog real x).DrawsSafe)
    (start : L1CycleStartPremises357S canon inv s c acc)
    (hw : Boundary.cycleSvcWord s ≠ none) : ¬ NoTargetRetryV2 real inv s t := by
  rintro ⟨sF, sX, drawn, w, d, cs, e, u, _, _, reach, cl, hc, _, hrun, see, _⟩
  have svc := svcWord_of_reachExec start.runState.aarch64 start.runState.hnoReset hw reach
  obtain ⟨hf, he⟩ := decoded_svc hSvcCanon start.word.invCanon svc cl
  clear cl
  obtain ⟨f, W, hi, x⟩ := d
  dsimp only at hf he cs hc hrun
  subst hf
  obtain rfl := eq_of_heq he
  have noSee := (hSvcNoSee cs hc x).run hP (hSvcDraws cs hc x) hrun
  rw [noSee] at see
  cases see

end OSWitness.Deploy.Execution.Proof
