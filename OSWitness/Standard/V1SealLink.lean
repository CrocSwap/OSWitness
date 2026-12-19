/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SealHardware

/-!
# The link from a seal cut: statement only (Doug D2645, steps 1-2)

This module states the link proposition and its consumers. It proves nothing about the link.
`SealLink` is a proposition. Consumers take it as a hypothesis. Proving it stays HELD (D2645).
Basis: DESIGN e46dcd8c §3.1, SealX rev3 462b1f35, `V1SealHardware`, F1–F5 in place (D2642), slice
`oneCycleSvcStop`.

Everything is fixed upstream, before any witness: the deployment `D`, the seal predicate `X`,
the receipt source `S` (membership, raw atomic predicate, terminal footprint, repark marks)
and the chip configuration `C`. The link quantifies over every actual receipt (so over every
execution, including two receipts that erase to the same `RealRun`) and, through `Prefixes`,
over every finite prefix.

* `Obs`, `Receipt` and `History`: the indexed history. Each raw action carries its receipt
  (`History.source` and `Obs.repark`): a Sail cycle (`.user`, with its recorded hardware cycle
  through `labels`), a kernel event (`.entry t`), a wake, an environment step or a repark.
* `LocalLaws`: `Ystep` per index, plus `ReparkStep` at a marked repark (D2642 F2). These are the
  accepted local step contracts, inputs of the link.
* `CutExec`: the externally fixed execution at the cut (SCRun on the representable list with
  the source-indexed `atomicOK`, initialization, first record, births, StartsAt, live and
  unique start slots, first-register match). It never contains `KernelStep`, `OwnStep`, a view, a window or a link
  conclusion. `Corresponds` (signed) supplies the occurrence correspondence, `Aligned` and
  every slot's ordered states. `EndLaws` is the observed end of each receipt (V HOLD 741f).
* The AF/dirty walk-write slot: `TTWCovered covTTW` states that every recorded user-cycle log
  satisfies `covTTW`. It is a parameter with the signature of IW D2640 `CoveredTTW armCls`
  (IW 88f550eaa), which OSW's IW pin 8b12379 does not have yet. It is instantiated at the next
  repin.
* `LinkFacts`: what the link gives for one receipt, the projections consumers read: cut
  attribution and ordered states for every slot, single thread, no birth, `Aligned` labels,
  `SeqRunK`, `Boundaries`, and one `IndexedView` with the raw `ks` distinct from the view,
  ending at `EndpointF` with `S.termFP` and the receipt's own ending.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.SealLink
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open OSWitness.Standard.V1ProcessFrame OSWitness.Standard.SealHardware OSWitness.Deploy.MemLink
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

/-- The receipt source, fixed upstream (mirrors CF `SealX.Source`). Neither membership nor a
raw action predicate depends on success, a view proof or card conclusions. `repark b i` marks
raw action `i` of receipt `b` as a repark (D2642 F2). -/
structure Obs where
  actual : Receipt → Prop
  atomicOK : Receipt → Nat → RunStep → Prop
  termFP : LinuxK → Nat → Nat → Prop
  repark : Receipt → Nat → Prop

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
  (real : Type) [SailReal real] (D : DeploymentConstraints (linuxOS vvar vdso fa))
  (tidOf : Nat → Nat) (main : Nat) (filters : List (List Nat)) (S : Obs)

/-- Coverage of the deployment's executions by the actual receipts, bound at use. -/
def Covers : Prop := ∀ x, D.Executes x ↔ ∃ b, S.actual b ∧ b.run = x

/-- Per-index receipts with their local laws: `Ystep` at every unmarked action and
`ReparkStep` at every marked one. -/
def LocalLaws : Prop :=
  ∀ b, S.actual b → ∀ (i : Nat) (st : RunStep) (k l : LinuxK),
    b.history.seq[i]? = some st → b.history.ks[i]? = some k → b.history.ks[i + 1]? = some l →
    (S.repark b i ∧ ReparkStep (linuxOS vvar vdso fa) tidOf k l st) ∨
    (¬ S.repark b i ∧ Local vvar vdso fa real D tidOf k l st (b.history.source i))

/-- The fixed execution at the cut, for every actual receipt: the accepted SCRun with the
source-indexed `atomicOK`, the run's initial memory and start, the first kernel record, the
record count and the independently indexed births (`Observed`), the raw first-register
match (a started thread's first raw action starts at its start registers), birth attribution
(an action of a slot with no start follows a recorded birth of that slot; with `Observed.births`
this gives `StartsAt`, §3.1, V 405f), and the start slots: every started slot is live
in the cut record and slots are attributed to distinct threads. -/
def CutExec : Prop :=
  ∀ b, S.actual b → Observed real (S.atomicOK b) b.start b.kernel main b.run b.history ∧
    (∀ (i : Nat) (st : RunStep) (s : State), b.history.seq[i]? = some st →
      b.run.start st.n = some s →
      (∀ (m : Nat) (c : RunStep), m < i → b.history.seq[m]? = some c → c.n ≠ st.n) →
      st.pre.regs = s.regs) ∧
    (∀ (j : Nat) (st : RunStep), b.history.seq[j]? = some st → b.run.start st.n = none →
      ∃ i, i < j ∧ b.history.birth i st.n) ∧
    (∀ i s, b.run.start i = some s → tidOf i ∈ b.kernel.threads) ∧
    (∀ i j s t, b.run.start i = some s → b.run.start j = some t → tidOf i = tidOf j → i = j)

/-- The seal predicate fixes the cut record's threads, filters and mode. -/
def SealCut (X : LinuxK → State → Prop) : Prop :=
  ∀ k s, X k s → k.threads = [tidOf main] ∧ k.seccompFilters = filters ∧
    k.seccompStrict = false

/-- The end of each actual receipt, as observed (receipt fidelity, premise evidence as in
`Deploy.Trust`): at the last raw boundary and the last kernel record, its own ending meets
`EndpointF` with the fixed terminal footprint. For a live receipt (`ending = none`) this is
the output law `O.Output kf = b.run.output`. -/
def EndLaws : Prop :=
  ∀ b, S.actual b → ∀ kf sf, b.history.ks.getLast? = some kf →
    cutBoundary b.start b.history.seq b.history.seq.length = some sf →
    EndpointF (linuxOS vvar vdso fa) real S.termFP (tidOf main) kf sf b.run b.ending

/-- Every finite prefix of an actual receipt, the full length included, is a live actual
receipt (`ending = none`) from the same cut and the same start slots, with the same raw
actions, records, sources, labels and repark marks up to its length. Its output is then
fixed by `EndLaws`. -/
def Prefixes : Prop :=
  ∀ b, S.actual b → ∀ n, n ≤ b.history.seq.length → ∃ b', S.actual b' ∧
    b'.start = b.start ∧ b'.kernel = b.kernel ∧ b'.run.start = b.run.start ∧
    b'.ending = none ∧
    b'.history.seq = b.history.seq.take n ∧ b'.history.ks = b.history.ks.take (n + 1) ∧
    ∀ i, i < n → b'.history.source i = b.history.source i ∧ b'.labels i = b.labels i ∧
      (S.repark b' i ↔ S.repark b i)

/-- The AF/dirty walk-write slot in the user-cycle step: every recorded user-cycle log of an
actual receipt satisfies `covTTW` (IW D2640 `CoveredTTW armCls` at the repin). Classification
and range stay the separate proof target `SealCovRange` (DESIGN §4.0), an input here. -/
def TTWCovered (covTTW : List Sail.ConcurrencyInterfaceV1.Event → Prop) : Prop :=
  ∀ b, S.actual b → ∀ j c, sealObs b j = some c → covTTW c.trace.log

/-- The inputs of the link, all fixed before any receipt: coverage of `D.Executes`, the seal
predicate at every actual cut, the seal record's configuration and the filter policy, the
C2 and HwISA clauses on the actual receipts, TTW coverage, `SealCovRange` (its own proof
target), the signed occurrence
correspondence (`Corresponds`, with `Aligned` and every slot's ordered states), the local
laws, the cut execution, the end laws and prefix closure. -/
structure LinkInputs (X : LinuxK → State → Prop) (C : ChipMemConfig)
    (covTTW : List Sail.ConcurrencyInterfaceV1.Event → Prop) : Prop where
  covers : Covers vvar vdso fa D S
  atSeal : ∀ b, S.actual b → X b.kernel b.start
  sealCut : SealCut tidOf main filters X
  policy : Policy fa filters
  c2 : SealC2At S.actual C
  isa : SealHwISAC S.actual real
  ttw : TTWCovered S covTTW
  covRange : SealCovRange S.actual
  corresponds : Corresponds S.actual main
  laws : LocalLaws vvar vdso fa real D tidOf S
  exec : CutExec real tidOf main S
  ends : EndLaws vvar vdso fa real tidOf main S
  prefixes : Prefixes S

/-- What the link gives for one receipt: the projections consumers read. The raw records
`b.history.ks` and the view are different lists with different indices. -/
structure LinkFacts (b : Receipt) : Prop where
  cut : Cut tidOf main filters b.run b.kernel b.history.seq
  single : SingleThread main b.run
  noBirth : ∀ i m, ¬ b.history.birth i m
  aligned : Aligned b.history.seq b.labels
  run : SeqRunK (linuxOS vvar vdso fa) real D tidOf main b.run b.kernel b.history.seq b.history.ks
  boundaries : Boundaries (linuxOS vvar vdso fa) real D (tidOf main) main b.start
    b.history.seq b.history.ks
  view : ∃ v kf sf, IndexedView (linuxOS vvar vdso fa) real D (tidOf main) main b.start
      b.kernel b.history.seq b.history.ks v kf sf ∧ b.history.ks.getLast? = some kf ∧
    EndpointF (linuxOS vvar vdso fa) real S.termFP (tidOf main) kf sf b.run b.ending

/-- The structural inputs: `LinkInputs` without the hardware clauses (C2, HwISA, TTW slot,
`SealCovRange`). The link facts are structural: SCRun is supplied by `CutExec`, so the view,
the sequential run, `Aligned` and the endpoint need no hardware clause. A coverage proof that
needs the indexed view can use `StructLink` first. -/
structure StructInputs (X : LinuxK → State → Prop) : Prop where
  covers : Covers vvar vdso fa D S
  atSeal : ∀ b, S.actual b → X b.kernel b.start
  sealCut : SealCut tidOf main filters X
  policy : Policy fa filters
  corresponds : Corresponds S.actual main
  laws : LocalLaws vvar vdso fa real D tidOf S
  exec : CutExec real tidOf main S
  ends : EndLaws vvar vdso fa real tidOf main S
  prefixes : Prefixes S

/-- **The structural link (D2645), a proposition**, available before hardware coverage. -/
def StructLink (X : LinuxK → State → Prop) : Prop :=
  StructInputs vvar vdso fa real D tidOf main filters S X →
    ∀ b, S.actual b → LinkFacts vvar vdso fa real D tidOf main filters S b

/-- **The link (D2645), a proposition.** Under the inputs, every actual receipt has the link
facts. Not proved here (D2645 HELD). -/
def SealLink (X : LinuxK → State → Prop) (C : ChipMemConfig)
    (covTTW : List Sail.ConcurrencyInterfaceV1.Event → Prop) : Prop :=
  LinkInputs vvar vdso fa real D tidOf main filters S X C covTTW →
    ∀ b, S.actual b → LinkFacts vvar vdso fa real D tidOf main filters S b

variable {vvar vdso fa real D tidOf main filters S}
  {X : LinuxK → State → Prop} {C : ChipMemConfig}
  {covTTW : List Sail.ConcurrencyInterfaceV1.Event → Prop}

/-! ## Consumers (compiled against the link as a hypothesis) -/

/-- The full inputs contain the structural ones. -/
def LinkInputs.struct (inp : LinkInputs vvar vdso fa real D tidOf main filters S X C covTTW) :
    StructInputs vvar vdso fa real D tidOf main filters S X :=
  ⟨inp.covers, inp.atSeal, inp.sealCut, inp.policy, inp.corresponds, inp.laws, inp.exec,
    inp.ends, inp.prefixes⟩

/-- Consumer 0: the structural link gives the full link. -/
theorem StructLink.link (h : StructLink vvar vdso fa real D tidOf main filters S X) :
    SealLink vvar vdso fa real D tidOf main filters S X C covTTW :=
  fun inp => h (LinkInputs.struct inp)

/-- Consumer 1: every actual receipt has its link facts. -/
theorem SealLink.facts (link : SealLink vvar vdso fa real D tidOf main filters S X C covTTW)
    (inp : LinkInputs vvar vdso fa real D tidOf main filters S X C covTTW)
    {b : Receipt} (hb : S.actual b) : LinkFacts vvar vdso fa real D tidOf main filters S b :=
  link inp b hb

/-- Consumer 2: the premise shape on the cut domain. Each actual receipt is a single-threaded
sequential run from its cut, ending at `EndpointF` for its own ending. Its view and raw records
are those of the link. No launch record (`LaunchK`, `LaunchGround`) is claimed. -/
theorem SealLink.seqRun (link : SealLink vvar vdso fa real D tidOf main filters S X C covTTW)
    (inp : LinkInputs vvar vdso fa real D tidOf main filters S X C covTTW)
    {b : Receipt} (hb : S.actual b) :
    SingleThread main b.run ∧
    SeqRunK (linuxOS vvar vdso fa) real D tidOf main b.run b.kernel b.history.seq b.history.ks ∧
    (threadStates b.history.seq main).map userSide = (b.run.states main).map userSide ∧
    ∃ kf sf, b.history.ks.getLast? = some kf ∧
      cutBoundary b.start b.history.seq b.history.seq.length = some sf ∧
      EndpointF (linuxOS vvar vdso fa) real S.termFP (tidOf main) kf sf b.run b.ending := by
  have F := SealLink.facts link inp hb
  obtain ⟨v, kf, sf, hv, hl, he⟩ := F.view
  exact ⟨F.single, F.run, F.cut.observed main, kf, sf, hl, hv.tail.2.1, he⟩

/-- Consumer 3: the cycles the hardware clauses read are exactly the labelled cycles of the
history, in order (`Aligned`), so `SealCovRange` and `SealSCRun` are about the same occurrences
as the view. -/
theorem SealLink.aligned (link : SealLink vvar vdso fa real D tidOf main filters S X C covTTW)
    (inp : LinkInputs vvar vdso fa real D tidOf main filters S X C covTTW)
    {b : Receipt} (hb : S.actual b) :
    Aligned b.history.seq b.labels ∧
      SCRun real (S.atomicOK b) b.start.mem b.history.seq :=
  ⟨(SealLink.facts link inp hb).aligned, (inp.exec b hb).1.sc⟩

end OSWitness.Standard.SealLink
end
