/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutLink
public import OSWitness.Standard.V1D2633Fixes

@[expose] public noncomputable section
namespace OSWitness.Standard.SealHardware
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open OSWitness.Standard.V1ProcessFrame OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

/-- Preselected execution and observations, prior to any conformance check.
The history includes all kernel records, even around environment actions. -/
structure Receipt where
  start : State
  kernel : LinuxK
  run : RealRun
  history : History
  labels : Labels
  ending : Option OSWitness.Standard.D2633.StopF

def sealObs (a : Receipt) (j : Nat) : Option CycleObs :=
  (cycles a.history.seq a.labels)[j]?

variable (source : Receipt → Prop)

def SealExecutesC (tr : Conformance.HwTrace) : Prop :=
  ∃ a j c, source a ∧ sealObs a j = some c ∧ tr = toIface c.trace

def SealC2At (C : ChipMemConfig) : Prop :=
  Conformance.ConformsTraceV2 C (SealExecutesC source)

def SealHwISAC (real : Type) [SailReal real] : Prop :=
  ∀ a, source a → ∀ j c, sealObs a j = some c → ∃ m' : Mem,
    HwISA (IsaWitness.Std.Cycle.machineTop real) c.trace (resetSeeV42 c.pre) m' ∧
    withMem c.post.mem
      (IsaWitness.Std.Cycle.machineTop real {resetSeeV42 c.pre with mem := m'}) =
      .ok () c.post

/-- D-HWAFDBM remains external. Exempt exactly valued walk writes from
classification. Preserve their bounds, physical bytes and event order. -/
def SealCovered (e : Sail.ConcurrencyInterfaceV1.Event) : Prop :=
  match e with
  | .memWrite _ _ _ (.AK_ttw _) (some _) _ => True
  | _ => Thread.Covered Thread.armCls e

/-- Target to derive on the observed hardware runs, separate from SC. -/
def SealCovRange : Prop :=
  ∀ a, source a → ∀ j c, sealObs a j = some c →
    ∀ e ∈ c.trace.log, SealCovered e ∧ Thread.InRange e

def SealSCRun (real : Type) [SailReal real] (atomicOK : Receipt → Nat → RunStep → Prop) : Prop :=
  ∀ a, source a → OSWitness.Machine.SCRun real (atomicOK a) a.start.mem a.history.seq

/-- Occurrence correspondence remains independent of the four clauses.
Alignment never follows from the relaxed SealCovered via the old converter. -/
def Corresponds (main : Nat) : Prop :=
  ∀ a, source a → a.run.init = a.start.mem ∧ a.run.start main = some a.start ∧
    a.history.ks[0]? = some a.kernel ∧
    a.history.ks.length = a.history.seq.length + 1 ∧
    Aligned a.history.seq a.labels ∧
    (∀ n, (threadStates a.history.seq n).map userSide = (a.run.states n).map userSide)

end OSWitness.Standard.SealHardware
end
