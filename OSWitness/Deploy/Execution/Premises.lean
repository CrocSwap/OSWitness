/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Chip.Interface.CycleData
public import OSWitness.Deploy.Maintained

open IsaWitness.Release.Export.Assumptions (WordPremises WordPremises357S)
open IsaWitness.Release.Export.Assumptions (ChipPremises RunPremises)
@[expose] public noncomputable section

namespace OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Std.Release
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Translate
set_option autoImplicit false

/-- L1 cycle-start premises grouped by supplier (D186, generic in `canon`). -/
structure L1CycleStartPremises (canon inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) : Prop where
  chip : ChipPremises s
  osMaintained : OsMaintainedPremises s
  word : WordPremises canon inv s c acc
  runState : RunPremises s c acc

/-- L1 cycle-start premises, structural word version (D368, generic in `canon`). -/
structure L1CycleStartPremises357S (canon inv : InventoryWitnesses) (s : State)
    (c : Translate.Cfg) (acc : AccessDescriptor) : Prop where
  chip : ChipPremises s
  osMaintained : OsMaintainedPremises s
  word : WordPremises357S canon inv s c acc
  runState : RunPremises s c acc

/-- [F] Lane L1 (`M2`) Release.Premises contract. -/
class UserPremisesFacts (canon : InventoryWitnesses) : Prop where
  readableLeaf_fetch_read : ∀ {s : State} {va : BitVec 64} (_ : ReadableLeaf s va)
    {b : BitVec 8}, el0FetchByte? s va = some b → el0ReadByte? s va = some b
  wordPremises_of_flat : ∀ {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {inv : InventoryWitnesses} (_ : RunPremises s c acc) (f : BitVec 64 → BitVec 8)
    (_ : s.regs._PC.toNat % 4 = 0)
    (_ : ∀ i : Fin 4, ReadableLeaf s (s.regs._PC + BitVec.ofNat 64 i.val))
    (_ : ∀ i : Fin 4, ∀ b, el0ReadByte? s (s.regs._PC + BitVec.ofNat 64 i.val) = some b →
      f (s.regs._PC + BitVec.ofNat 64 i.val) = b)
    (_ : ∃ k, classifyForm (flatWordAt f s.regs._PC) = some k ∧ (inv k).isSome)
    (_ : LdxpOverlap128Word (flatWordAt f s.regs._PC) = false)
    (_ : ImpDefSysWord (flatWordAt f s.regs._PC) = false)
    (_ : EsbWord (flatWordAt f s.regs._PC) = true →
      s.regs.PSTATE.A = 0#1 ∧ VEsbActive s.regs = false ∧
      _get_EDSCR_Type_INTdis (Register._EDSCR.get s.regs) = 0b00#2)
    (_ : featureAt s.regs .FEAT_LS64 = true → ∀ k ∈ ls64Forms, inv k = none)
    (_ : ∀ k w, inv k = some w → canon k = some w)
    {P : BitVec 32 → Prop} (_ : P (flatWordAt f s.regs._PC)),
    WordPremises canon inv s c acc ∧
    ∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true)
        s.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        P (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa)
  svc_no_retry : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor},
    L1CycleStartPremises357S canon inv s c acc → Boundary.cycleSvcWord s ≠ none →
    ¬ NoTargetRetryV2 real inv s t
  entryHostPC_of_cycle : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor},
    L1CycleStartPremises357S canon inv s c acc → CfgScope s → WitnessedRetry inv s c acc →
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t → t.regs.PSTATE.EL ≠ 0#2 →
    EntryHostPC s t

end OSWitness.Deploy.Execution.Assumptions
