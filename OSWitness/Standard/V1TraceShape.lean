/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1TraceControls
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Export
public import IsaWitness.Std.MemModel.Bridge.InRange.Export

/-! D2730. Coverage and range on each observed cycle. The state for
descriptor separation is the labelled pre-state with trace memory.
HwISA may use a different memory. No read-latest premise is used here. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.SealStep
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Deploy
open OSWitness.Deploy.MemLink OSWitness.Standard.V1ProcessFrame
open IsaWitness.Std (State featureAt)
open IsaWitness.Std.Translate
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj
set_option autoImplicit false

/-- Y covers low-half translations, including reads outside the work set.
E0PD1 excludes the remaining reads. Descriptor walks may use either half. -/
theorem readDescDisj_of_access [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Step.S3Straddle.Facts] [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
    {F : VA → Prop} {k : LinuxK} {s : State}
    (access : EntryY.AccessOK F k s) (noRme : featureAt s.regs .FEAT_RME = false)
    (e0 : IsaWitness.Std.Cycle.EL0E0pd1 s.regs) : ReadDescDisj s := by
  intro x y c pa cfg read
  cases high : x.getLsbD 55 with
  | false => exact access.tables x pa high (.inl read) y c cfg ⟨false, true, false, true⟩
  | true => rw [upperReadNone noRme e0 high] at read; cases read

/-- Attribution of data and walk bytes at this cycle's pre-state.
These are the two event-origin obligations of the walk disjointness proof. -/
structure TraceOrigins (s : State) (c : CycleObs) : Prop where
  data : ClsTouchesEl0 s c.trace.log
  walk : TTWWritesInWalk s c.trace.log

/-- One way to furnish origins via matched TTW reads. A GIC interception
would invalidate this route, so the exclusion is explicit. -/
theorem traceOrigins_of_reads {real : Type} [SailReal real] {s : State} {c : CycleObs}
    (isa : PointwiseHwISAC real c) (data : ClsTouchesEl0Data s c.trace.log)
    (noGic : ∀ pa n va v tag,
      Sail.ConcurrencyInterfaceV1.Event.memWrite pa n va (.AK_ttw ()) (some v) tag ∈ c.trace.log →
        pa >>> 16 ≠ ArmFull.Functions.GIC_BASE.toNat)
    (reads : ∀ pa n va tag,
      Sail.ConcurrencyInterfaceV1.Event.memRead pa n va (.AK_ttw ()) tag ∈ c.trace.log →
        ∀ a, pa ≤ a → a < pa + n → IsWalkByte s a) : TraceOrigins s c := by
  obtain ⟨_, hw, _⟩ := isa
  exact ⟨clsTouchesEl0_of_data data,
    ttwWritesInWalk_of_ttwWriteRead (machineTop_hwISA_ttwWriteRead real hw noGic) reads⟩

variable {M : RealSys} {main : Nat} {real : Type} [SailReal real]

/-- Both endpoint equations in the label replace memory only. The final
HwISA equation likewise preserves the event buffer. Thus the actual event
suffix is exactly the observed log, even when HwISA used a different
starting memory. This equality does not require the Sail step. -/
theorem observedLog (shape : AdequateShape main M) (isa : AdequateIsa real M)
    {k st c src l} (step : M.step k st (some c, src) l) :
    c.trace.log = st.post.events.toList.drop st.pre.events.size := by
  obtain ⟨_, kind, _, label, _⟩ := shape k st c src l step
  unfold Label at label
  rw [kind] at label
  obtain ⟨b, eq, start, finish⟩ := label
  cases eq
  obtain ⟨m, hw, post⟩ := isa k st c src l step
  have events := congrArg (fun r => (finSt r).events) post
  rw [finSt_withMem] at events
  rw [← hw.1, newEvents, start, finish]
  exact congrArg (fun es => es.toList.drop c.pre.events.size) events

/-- Transfer an origin proof on the actual labelled transition. The
supplier can use an independently established Sail step if available. -/
theorem traceOrigins_of_step (shape : AdequateShape main M) (isa : AdequateIsa real M)
    {k st c src l} (step : M.step k st (some c, src) l)
    (data : ClsTouchesEl0 st.pre (st.post.events.toList.drop st.pre.events.size))
    (walk : TTWWritesInWalk st.pre (st.post.events.toList.drop st.pre.events.size)) :
    TraceOrigins st.pre c := by
  constructor <;> rw [observedLog shape isa step]
  · exact data
  · exact walk

/-- The D export instantiated at the actual HwISA starting registers. -/
def Classification (real : Type) [SailReal real] : Prop :=
  ∀ {x : HwTrace} {s : State} {m : Mem},
    HwISA (IsaWitness.Std.Cycle.machineTop real) x s m →
    s.regs.PSTATE.EL = 0#2 → TraceControls s → OnlyTTWUnclassified x.log

theorem coverageOfClassification (classify : Classification real)
    (shape : AdequateShape main M) (isa : AdequateIsa real M)
    (controls : ∀ k st c src l, M.step k st (some c, src) l → TraceControls st.pre)
    (tables : ∀ k st c src l, M.step k st (some c, src) l → ReadDescDisj st.pre)
    (origins : ∀ k st c src l, M.step k st (some c, src) l → TraceOrigins st.pre c) :
    ∀ k st c src l, M.step k st (some c, src) l →
      Thread.CoveredTTW Thread.armCls c.trace.log ∧ (∀ e ∈ c.trace.log, Thread.InRange e) := by
  intro k st c src l h
  obtain ⟨_, kind, _, label, el, _, _⟩ := shape k st c src l h
  unfold Label at label
  rw [kind] at label
  obtain ⟨b, eq, start, _⟩ := label
  cases eq
  have ctrl := controls k st c src l h
  rw [start] at el ctrl
  obtain ⟨_, hw, _⟩ := isa k st c src l h
  have reset : TraceControls (resetSeeV42 c.pre) := ⟨ctrl.a64, ctrl.idle, ctrl.off⟩
  have cls := classify hw el reset
  have origin := origins k st c src l h
  exact ⟨coveredTTW_of_walkDisj (tables k st c src l h) cls origin.data origin.walk,
    InRange.machineTop_hwISA_inRange real hw⟩

/-- Single-threadedness is a separate field of the hardware trace. -/
theorem realTraceShapeOfCoverage
    (single : ∀ k st c src l, M.step k st (some c, src) l → c.trace.singleThreaded)
    (coverage : ∀ k st c src l, M.step k st (some c, src) l →
      Thread.CoveredTTW Thread.armCls c.trace.log ∧ (∀ e ∈ c.trace.log, Thread.InRange e)) :
    RealTraceShape M :=
  fun k st c src l h => ⟨single k st c src l h, coverage k st c src l h⟩

end OSWitness.Standard.SealStep
end
