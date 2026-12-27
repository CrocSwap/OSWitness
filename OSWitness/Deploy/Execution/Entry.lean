/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserEntry
public import OSWitness.Deploy.Execution.Premises

@[expose] public noncomputable section

namespace OSWitness.Deploy.Execution.Assumptions
open IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
set_option autoImplicit false

/-- [F] Lane L1 (`M1`) Cycle.Proof contract. -/
class UserEntryFacts (canon : InventoryWitnesses) : Prop where
  fpsrSets_refl : ∀ a, FpsrSets a a
  fpsrSets_trans : ∀ {a b c}, FpsrSets a b → FpsrSets b c → FpsrSets a c
  projRegsFP_refl : ∀ x, ProjRegsFP x x
  projRegsFP_trans : ∀ {x y z}, ProjRegsFP x y → ProjRegsFP y z → ProjRegsFP x z
  projEndFP_congr : ∀ {r r' u}, projRegs r = projRegs r' → (ProjEndFP r u ↔ ProjEndFP r' u)
  projRegs_of_execForm : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s sF sX sExec : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields},
    S3HypG canon inv s c acc → ReachExec s sF sX drawn w →
    ExecForm real inv w sX sExec d cs → projRegs sExec = projRegs s
  entryOffsetFP_of_cycle : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor},
    L1CycleStartPremises357S canon inv s c acc → CfgScope s → WitnessedRetry inv s c acc →
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t → t.regs.PSTATE.EL ≠ 0#2 →
    (Boundary.cycleSvcWord s = none →
      ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
        ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs →
        (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
        ∀ u, (∀ e, (cs.prog real d.fields).run r = .error (.User e) u →
          (IsUNDEFINED e || IsUNPREDICTABLE e) = true → ExecW sX u → projRegs u = projRegs r) ∧
        ((cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u →
          u.regs.PSTATE.EL ≠ 0#2 → ProjEndFP r u)) →
    EntryOffsetFP s t

end OSWitness.Deploy.Execution.Assumptions
