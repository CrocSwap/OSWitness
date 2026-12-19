/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CutStop
public import OSWitness.Standard.V1CutCycles

/-! Conditional link for one arbitrary cut history. The deployment owns
the observations at the cut, each action, and the actual endpoint. No
launch, progress, common cycle projection or first action is required. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat} {filters : List (List Nat)}
  {s₀ : State} {k₀ k l : LinuxK} {st : RunStep} {x : RealRun} {h : History}
  {atomicOK : Nat → RunStep → Prop}

variable {effects : LinuxK → Nat → Stop → Prop} {ending : Option Stop} {f : Labels}

def EndingAt (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (real : Type) [SailReal real] (tid : Nat)
    (effects : LinuxK → Nat → Stop → Prop) (s₀ : State) (x : RealRun) (h : History)
    (ending : Option Stop) : Prop :=
  ∀ k s, h.ks[h.seq.length]? = some k → cutBoundary s₀ h.seq h.seq.length = some s →
    Endpoint (linuxOS vvar vdso fa) real tid effects k s x ending

structure LinkFromCut (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (real : Type) [SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat) (main : Nat)
    (effects : LinuxK → Nat → Stop → Prop) (s₀ : State) (k₀ : LinuxK)
    (x : RealRun) (h : History) (f : Labels) (ending : Option Stop) : Prop where
  single : SingleThread main x
  noBirth : ∀ i m, ¬ h.birth i m
  run : SeqRunK (linuxOS vvar vdso fa) real D tidOf main x k₀ h.seq h.ks
  boundaries : Boundaries (linuxOS vvar vdso fa) real D (tidOf main) main s₀ h.seq h.ks
  ordered : ∀ n, (threadStates h.seq n).map userSide = (x.states n).map userSide
  aligned : Aligned h.seq f
  view : ∃ v k s, IndexedView (linuxOS vvar vdso fa) real D (tidOf main) main s₀ k₀
    h.seq h.ks v k s ∧ h.ks.getLast? = some k ∧
    Endpoint (linuxOS vvar vdso fa) real (tidOf main) effects k s x ending

theorem Observed.project (obs : Observed real atomicOK s₀ k₀ main x h)
    (laws : Ystep vvar vdso fa real D tidOf h) (pol : Policy fa filters)
    (cut : Cut tidOf main filters x k₀ h.seq) (lab : Aligned h.seq f)
    (last : EndingAt vvar vdso fa real (tidOf main) effects s₀ x h ending) :
    LinkFromCut vvar vdso fa real D tidOf main effects s₀ k₀ x h f ending := by
  have b := obs.boundaries laws pol cut
  obtain ⟨v, k, s, hv⟩ := b.toView obs.length obs.first
  refine ⟨cut.single (obs.path laws) pol, obs.noBirth laws pol cut.installed cut.mode,
    obs.run laws pol cut, b, cut.observed, lab, v, k, s, hv, ?_,
    last k s hv.tail.1 hv.tail.2.1⟩
  rw [List.getLast?_eq_getElem?, obs.length, Nat.add_sub_cancel]
  exact hv.tail.1

end OSWitness.Standard.V1ProcessFrame
end
