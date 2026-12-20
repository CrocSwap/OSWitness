/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1EntryY
public import OSWitness.Deploy.V1Defs
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Interface.S3Straddle

/-! D2730. State-local consequences of the existing observer, translation
and Y controls. Apply these at the actual pre-state of each cycle. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.SealStep
open Sail OSWitness.Machine OSWitness.Linux OSWitness.Deploy
open IsaWitness.Std (State featureAt)
open IsaWitness.Std.Translate
open IsaWitness.ModelIface
set_option autoImplicit false

/-- The hidden sample-in-flight latch and the profiling-buffer enable bit
are distinct. The V1 observer policy fixes both. -/
structure TraceControls (s : State) : Prop where
  a64 : s.regs.PSTATE.nRW = 0#1
  idle : ArmFull.Register.SPESampleInFlight.get s.regs = false
  off : ArmFull.Functions._get_PMBLIMITR_EL1_Type_E
    (ArmFull.Register.PMBLIMITR_EL1.get s.regs) = 0#1

theorem traceControls_of_quiet {s : State} (a64 : s.regs.PSTATE.nRW = 0#1)
    (quiet : V1.v1Observers.Quiet s) : TraceControls s := by
  have spe := quiet.2.2.2.1 rfl
  have idle := spe (.sysBool .SPESampleInFlight false) (by simp)
  have off := spe (.sys64 .PMBLIMITR_EL1 0 1 0#1) (by simp)
  simp only [IsaWitness.Std.Atom.holds, beq_iff_eq] at idle off
  exact ⟨a64, idle, off⟩

/-- E0PD1 blocks every upper-half read independently of the translation
tables. This uses the actual translation regime, including VHE. -/
theorem upperReadNone [ModelFacts.ForArch]
    [tf : Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [ss : Step.S3Straddle.Facts] [ar : Arch.S3Straddle.Facts]
    {s : State} (noRme : featureAt s.regs .FEAT_RME = false)
    (e0 : IsaWitness.Std.Cycle.EL0E0pd1 s.regs)
    {v : VA} (high : v.getLsbD 55 = true) : el0ReadPA? s v = none := by
  cases cfg : cfgAt s v with
  | none => simp [el0ReadPA?, cfg]
  | some c =>
    obtain ⟨_, facts⟩ := tf.cfgAt_facts cfg
    have r := ss.el0_regime_e0pd1 noRme facts.regime e0
    have block := ar.e0pd_upper_tcr cfg high r.1 r.2.1 r.2.2
    simp [el0ReadPA?, cfg, translate, block, okResult]

end OSWitness.Standard.SealStep
end
