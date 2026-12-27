/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Proof.PremisesApi
public import OSWitness.Deploy.Execution.Premises
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

/-! # User Lane L1: `L1CycleStartPremises` → `S3HypFullG` (D1040, v10 `Release.Premises.Api`) -/

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release

open OSWitness.Deploy.Execution.Assumptions
namespace OSWitness.Deploy.Execution.Proof
set_option autoImplicit false

theorem l1CycleStart_toS3HypFullG {canon inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : L1CycleStartPremises canon inv s c acc) : S3HypFullG canon inv s c acc :=
  { ready :=
      { el0 := h.runState.el0
        aarch64 := h.runState.aarch64
        aa64el0 := h.chip.aa64el0
        noAArch32Above := h.chip.noAArch32Above
        implementationParameters := h.chip.implementationParameters
        securityEncoding := h.chip.securityEncoding
        census := h.chip.census
        seeClean := h.runState.seeClean
        noTx := h.runState.noTx
        cfg := ⟨h.osMaintained.software, h.osMaintained.debugOff,
          h.osMaintained.catchQuiet, h.osMaintained.cycleReady⟩ }
    hacc := h.runState.hacc
    tr := h.runState.tr
    witnessed := h.word.witnessed
    classified := h.word.classified
    noResidual := h.runState.noResidual
    noLdxpDefect := h.word.noLdxpDefect
    noStep := h.osMaintained.noStep
    hnoReset := h.runState.hnoReset
    hnoIllegal := h.runState.hnoIllegal
    syncCfg := h.osMaintained.syncCfg
    intCfg := h.chip.intCfg
    ls64Out := h.word.ls64Out
    nonSecure := h.chip.nonSecure
    memCfg := h.osMaintained.memCfg
    gcsEnRes0 := h.chip.gcsEnRes0
    invCanon := h.word.invCanon
    ls64Dep := h.chip.ls64Dep
    noImpDefSys := h.word.noImpDefSys
    esbCfg := h.word.esbCfg
    noMteStoreOnly := h.chip.noMteStoreOnly
    pmuUserOff := h.osMaintained.pmuUserOff
    mte4PAuth2 := h.chip.mte4PAuth2
    el3SysTrapRes0 := h.chip.el3SysTrapRes0
    hdataBacked := h.osMaintained.dataBacked }

theorem l1CycleStart357S_toL1 {canon inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : L1CycleStartPremises357S canon inv s c acc) : L1CycleStartPremises canon inv s c acc :=
  ⟨h.chip, h.osMaintained, h.word.toWordPremises, h.runState⟩

theorem l1CycleStart357S_toS3HypFullG {canon inv : InventoryWitnesses} {s : State}
    {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : L1CycleStartPremises357S canon inv s c acc) : S3HypFullG canon inv s c acc :=
  l1CycleStart_toS3HypFullG (l1CycleStart357S_toL1 h)

end OSWitness.Deploy.Execution.Proof
