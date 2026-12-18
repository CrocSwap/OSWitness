/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.MemLink.Interface
/-!
# The memory-model trust link: proofs (D2168)

`sailCycle_of_memmodel` (statement 1) from `Bridge.b3_userCycleSCRun`; `trust_of_link`
(statement 2) by replacing each `.cycle` step's `Recorded` clause with statement 1;
`trust_of_linkFrom` (statement 3, D2311) the same way from a run position.
-/
public section
namespace OSWitness.Deploy.MemLink
open Sail OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

theorem scRun_iff (atomicOK : Nat → RunStep → Prop) (init : PhysMem) (seq : List RunStep) :
    SCRun real atomicOK init seq ↔
      SCRunWith (fun _ st => SailCycleV42 real st.pre st.post) atomicOK init seq := Iff.rfl

theorem sailCycle_of_memmodel : SailCycleOfMemModel O real D := by
  intro C P hC2 hisa hcr x hx j c hc
  obtain ⟨m', hI, hok⟩ := hisa x hx j c hc
  have hU : UserCycleSCRun (IsaWitness.Std.Cycle.machineTop real) c.trace (resetSeeV42 c.pre) m' :=
    b3_userCycleSCRun (real := real) C (ExecutesC O D P) hC2 c.trace
      ⟨x, j, c, hx, hc, rfl⟩ (fun e he => (hcr x hx j c hc e he).1)
      (fun e he => (hcr x hx j c hc e he).2) (resetSeeV42 c.pre) m' hI
  unfold SailCycleV42
  have e1 : resetSeeV42 {c.pre with mem := c.trace.mem} =
      {resetSeeV42 c.pre with mem := c.trace.mem} := rfl
  rw [e1, hU.1]
  generalize IsaWitness.Std.Cycle.machineTop real
    {resetSeeV42 c.pre with mem := m'} = r at hok ⊢
  cases r with
  | ok a u =>
    simp only [withMem, EStateM.Result.ok.injEq] at hok ⊢
    rw [← hok.2]
    cases a
    exact ⟨trivial, rfl⟩
  | error e u => simp [withMem] at hok

theorem trust_of_link (main : Nat) : TrustOfLink O real D tidOf main := by
  intro C P hC2 hisa hcr hL x hx hst
  obtain ⟨k0, seq, ks, kf, h1, h2, h3, h4, h5, h6⟩ := hL x hx hst
  refine ⟨k0, seq, ks, kf, h1, h2, ?_, h4, h5, h6⟩
  obtain ⟨a, b, ⟨sc1, sc2, sc3, sc4⟩, rest⟩ := h3
  refine ⟨a, b, ⟨fun i st hi => ?_, sc2, sc3, sc4⟩, rest⟩
  have h := sc1 i st hi
  obtain ⟨n, env, kind, pre, post⟩ := st
  cases kind with
  | cycle =>
    obtain ⟨he, c, hc, hpre, hpost⟩ := h
    refine ⟨he, ?_⟩
    simp only at hpre hpost ⊢
    rw [hpre, hpost]
    exact sailCycle_of_memmodel O real D C P hC2 hisa hcr x hx _ c hc
  | atomic r w y sp => exact h

theorem trust_of_linkFrom (main : Nat) : TrustOfLinkFrom O real D tidOf main := by
  intro C P pos Start hC2 hisa hcr hL x hx n c0 hpos hc0 hst
  obtain ⟨kS, seq, ks, kf, hS, h3, h4, h5, h6⟩ := hL x hx n c0 hpos hc0 hst
  refine ⟨kS, seq, ks, kf, hS, ?_, h4, h5, h6⟩
  obtain ⟨a, b, ⟨sc1, sc2, sc3, sc4⟩, rest⟩ := h3
  refine ⟨a, b, ⟨fun i st hi => ?_, sc2, sc3, sc4⟩, rest⟩
  have h := sc1 i st hi
  obtain ⟨m, env, kind, pre, post⟩ := st
  cases kind with
  | cycle =>
    obtain ⟨he, c, hc, hpre, hpost⟩ := h
    refine ⟨he, ?_⟩
    simp only at hpre hpost ⊢
    rw [hpre, hpost]
    exact sailCycle_of_memmodel O real D C P hC2 hisa hcr x hx _ c hc
  | atomic r w y sp => exact h

theorem sealPos_spec : SealPosSpec := by
  intro P r x n h
  unfold sealPos at h
  split at h
  · rename_i hx; cases h; exact Classical.choose_spec hx
  · cases h

theorem sealPos_unique : SealPosUnique := by
  intro P r x n m hn hm; rw [hn] at hm; cases hm; rfl

end OSWitness.Deploy.MemLink
end
