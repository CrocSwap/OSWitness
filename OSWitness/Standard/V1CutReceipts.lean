/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1SingleThread

/-! First slice of the link from a cut. The source of histories is supplied
independently of the conclusions. This module proves the projection given
coverage, slot attribution and local Linux correspondence. It does not certify
the physical source of a receipt. -/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1ProcessFrame
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Source of an action. An entry retains the actual intermediate machine
state, and a wake retains the selected saved and replacement register sets. -/
inductive Source where
  | user
  | entry (t : State)
  | wake (saved restored : UserRegs)
  | environment
  | repark

/-- Raw observations. Birth is independently indexed so that omitting a
creation from the atomic labels cannot discharge the correspondence check. -/
structure History where
  seq : List RunStep
  ks : List LinuxK
  source : Nat → Source
  birth : Nat → Nat → Prop

/-- The nonterminal part of an execution, including the cut and any trailing
environment segment. The atomic predicate is fixed by the deployment. -/
structure Observed (real : Type) [SailReal real] (atomicOK : Nat → RunStep → Prop)
    (s₀ : State) (k₀ : LinuxK) (main : Nat) (x : RealRun) (h : History) : Prop where
  init : x.init = s₀.mem
  start : x.start main = some s₀
  sc : SCRun real atomicOK s₀.mem h.seq
  first : h.ks[0]? = some k₀
  length : h.ks.length = h.seq.length + 1
  births : ∀ i m, h.birth i m ↔ ∃ st, h.seq[i]? = some st ∧ st.spawns m

/-- Access sets on wake and environment actions. -/
def ChangedOnly (st : RunStep) (r w y : Nat → Prop) : Prop :=
  (∀ p, r p ↔ Changed st p) ∧ (∀ p, w p ↔ Changed st p) ∧ ∀ p, ¬ y p

/-- Per-occurrence correspondence. The entry's syscall footprint uses the
same exception state as classification and the kernel outcome. -/
def Local (vvar vdso : VA) (fa) (real : Type) [SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat)
    (k l : LinuxK) (st : RunStep) (src : Source) : Prop :=
  let O := linuxOS vvar vdso fa
  let tid := tidOf st.n
  match src with
  | .user => st.kind = .cycle ∧ l = k ∧ st.pre.regs.PSTATE.EL = 0#2 ∧
      st.post.regs.PSTATE.EL = 0#2
  | .entry t =>
    st.env = false ∧ EntryStep real st.pre t ∧
    (O.Event st.pre t k tid (.resume st.post tid l) ∨
      (O.Event st.pre t k tid (.block l) ∧ st.post = t)) ∧
    ∃ r w y sp, st.kind = .atomic r w y sp ∧
      let svc := SvcEntry st.pre t
      let nr := callNr (userSide t)
      let args := callArgs (userSide t)
      (∀ p, r p ↔ (svc ∧ BufPA st.pre (O.calls.readsOf nr args) p) ∨ Changed st p) ∧
      (∀ p, w p ↔ (svc ∧ BufPA st.pre (O.calls.writesOf nr args) p) ∨ Changed st p) ∧
      (∀ p, y p ↔ svc ∧ BufPA st.pre (O.calls.syncOf nr args) p) ∧
      (∀ m, sp = some m → tidOf m ∈ l.threads ∧ tidOf m ∉ k.threads)
  | .wake a b =>
    st.env = false ∧ st.pre.regs.PSTATE.EL ≠ 0#2 ∧ k.saved tid = some a ∧
    WakeRegs a b ∧ O.ReturnAs ⟨b, (userSide st.pre).map, (userSide st.pre).mem⟩ k tid
      (.resume st.post tid l) ∧
    ∃ r w y, st.kind = .atomic r w y none ∧ ChangedOnly st r w y
  | .repark => ReparkStep O tidOf k l st
  | .environment =>
    (st.env = true ∧ st.post.regs = st.pre.regs ∧ l.saved tid = k.saved tid ∧
    D.envEffects k tid (userSide st.pre) l (userSide st.post) ∧
    EnvStepSC O k tid (userSide st.pre) l (userSide st.post) ∧
    (ContentPreserving O k l (userSide st.pre) (userSide st.post) ∨
      LazyZero O k l (userSide st.pre) (userSide st.post) ∨ OneWord st) ∧
    ∃ r w y, st.kind = .atomic r w y none ∧ ChangedOnly st r w y) ∨
    ArrivalStep O k l st

def Ystep (vvar vdso : VA) (fa) (real : Type) [SailReal real]
    (D : DeploymentConstraints (linuxOS vvar vdso fa)) (tidOf : Nat → Nat)
    (h : History) : Prop :=
  ∀ (i : Nat) (st : RunStep) (k l : LinuxK), h.seq[i]? = some st →
    h.ks[i]? = some k → h.ks[i + 1]? = some l →
    Local vvar vdso fa real D tidOf k l st (h.source i)

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real] {D : DeploymentConstraints (linuxOS vvar vdso fa)}
  {tidOf : Nat → Nat} {main : Nat} {filters : List (List Nat)}
  {s₀ : State} {k₀ k l : LinuxK} {st : RunStep} {x : RealRun} {h : History}
  {atomicOK : Nat → RunStep → Prop}

theorem Local.action {src : Source} (hr : Local vvar vdso fa real D tidOf k l st src) :
    Action vvar vdso fa real D tidOf k l st := by
  cases src with
  | user => exact .inl ⟨hr.1, hr.2.1⟩
  | entry t =>
    obtain ⟨he, ht, ho, r, w, y, sp, hk, ha⟩ := hr
    exact .inr (.inl ⟨he, r, w, y, sp, hk, t, ht, ho, ha⟩)
  | wake a b =>
    obtain ⟨he, hel, hs, hw, ho, r, w, y, hk, ha⟩ := hr
    exact .inr (.inr (.inl ⟨he, r, w, y, hk, hel, a, b, hs, hw, ho, ha⟩))
  | environment =>
    rcases hr with ⟨he, hg, hs, hd, hsc, hw, r, w, y, hk, ha⟩ | hr
    · exact .inr (.inr (.inr (.inl (.inl ⟨he, r, w, y, hk, hd, hsc, hw, hg, hs, ha⟩))))
    · exact .inr (.inr (.inr (.inl (.inr hr))))
  | repark => exact .inr (.inr (.inr (.inr hr)))

theorem Observed.path (obs : Observed real atomicOK s₀ k₀ main x h)
    (laws : Ystep vvar vdso fa real D tidOf h) :
    Path vvar vdso fa real D tidOf k₀ h.seq h.ks := by
  refine ⟨obs.length, obs.first, ?_⟩
  intro i a ha
  have hi := (List.getElem?_eq_some_iff.mp ha).choose
  have len := obs.length
  have h₁ := List.getElem?_eq_getElem (l := h.ks) (i := i) (by omega)
  have h₂ := List.getElem?_eq_getElem (l := h.ks) (i := i+1) (by omega)
  exact ⟨_, _, h₁, h₂, (laws i a _ _ ha h₁ h₂).action⟩

theorem Observed.noBirth (obs : Observed real atomicOK s₀ k₀ main x h)
    (laws : Ystep vvar vdso fa real D tidOf h) (pol : Policy fa filters)
    (hf : k₀.seccompFilters = filters) (hs : k₀.seccompStrict = false) :
    ∀ i m, ¬ h.birth i m := by
  intro i m hb
  obtain ⟨_, hit, sp⟩ := (obs.births i m).mp hb
  exact (obs.path laws).noSpawn pol hf hs hit m sp

/-- Coverage and the local laws concern the same cut and all histories
selected by the external source. The single-thread conclusion mentions
only the original execution predicate. -/
theorem execSingleThread (pol : Policy fa filters) (source : RealRun → History → Prop)
    (covered : ∀ x, D.Executes x → ∃ h, source x h)
    (receipts : ∀ x, D.Executes x → ∀ h, source x h →
      Observed real atomicOK s₀ k₀ main x h ∧ Cut tidOf main filters x k₀ h.seq ∧
      Ystep vvar vdso fa real D tidOf h) :
    ExecSingleThread (linuxOS vvar vdso fa) D main := by
  intro x hx
  obtain ⟨h, hh⟩ := covered x hx
  obtain ⟨obs, cut, laws⟩ := receipts x hx h hh
  exact cut.single (obs.path laws) pol

end OSWitness.Standard.V1ProcessFrame
end
