/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Body
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.SveV1.C.Mid
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.ModelIface.Step.Export.UserSvcObserver
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SeeProjection
public import OSWitness.Deploy.Execution.ProjOfExec
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.EntryProjection

open IsaWitness.Release.Export.Assumptions (ChipPremises RunPremises)
public section
open OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Release.Export.Assumptions.ChipPremises
open IsaWitness.Release.Export.Assumptions.RunPremises
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.SveV1 IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Cycle.Proof.User IsaWitness.ModelIface.Step.Export.UserSvcObserver
namespace OSWitness.Deploy.Execution.Svc64
set_option autoImplicit false

variable {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem fetchHyp (chip : ChipPremises s) (os : OsMaintainedPremises s)
    (run : RunPremises s c acc) : FetchHyp s c acc :=
  ⟨⟨run.el0,run.aarch64,chip.aa64el0,chip.noAArch32Above,
    chip.implementationParameters,chip.securityEncoding,chip.census,run.seeClean,run.noTx,
    os.software,os.debugOff,os.catchQuiet,os.cycleReady⟩,run.hacc,run.tr,run.noResidual,
    os.noStep,run.hnoReset,run.hnoIllegal,os.syncCfg,chip.nonSecure,os.dataBacked⟩

variable [IsaWitness.ModelIface.Step.StepFacts]
  [fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
  [ec : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3Prefix.Facts]
  [IsaWitness.ModelIface.Step.UserSvc.Facts]

theorem svcAlts (H : FetchHyp s c acc) (word : Boundary.cycleSvcWord s ≠ none)
    (alt : Translate.Alt)
    (mem : alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
      s.regs._PC).alts) {pa a g p} (ok : alt.outcome = .ok pa a g p) :
    IsSvcWord (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = true := by
  unfold Boundary.cycleSvcWord at word
  cases hw : cycleA64Word s with
  | none => exact (word (by rw [hw])).elim
  | some w =>
    have svc : IsSvcWord w = true := by
      apply Classical.byContradiction
      intro bad
      exact word (by simp [hw,bad])
    obtain ⟨req,b,u,draw,poll⟩ := pendingFalse hw
    obtain ⟨m,dr,reach⟩ := reachFetch H draw poll
    have aligned : s.regs._PC.toNat % 4 = 0 := by
      apply Classical.byContradiction
      intro mis
      obtain ⟨cfg,_,_,regs⟩ := ec.reachFetch_step H.exec reach
      have pc : m.regs._PC = s.regs._PC := by rw [regs]; rfl
      obtain ⟨t,err,_⟩ := fa.fetchAlign_entry_post m cfg.1.user
        (fa.haltedAt_of_off cfg.1.off) cfg.1.off.mdscr.1 cfg.1.off.speIdle
        (by unfold IsaWitness.Std.Exception.CatchQuiet; rw [regs]; exact H.ready.cfg.catchQuiet)
        (by rw [pc]; exact mis) (by rw [regs]; exact H.syncCfg) cfg.2 (by rw [regs]; rfl)
      rw [pc] at err
      obtain ⟨_,good⟩ := cycleA64Word_fetch H.ready.aarch64 H.hnoReset reach hw
      cases err.symm.trans good
    obtain ⟨f,x,exec⟩ := fetchMapped H reach aligned mem ok
    rw [← Option.some.inj (hw.symm.trans (reachObserved H exec))]
    exact svc

end OSWitness.Deploy.Execution.Svc64
