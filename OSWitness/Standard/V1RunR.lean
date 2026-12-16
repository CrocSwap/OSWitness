/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CallLinuxR
/-!
# Every `linuxOSR` run is a `linuxOS` run (Phase C J6 carries 2 and 3; D1746)

`linuxOSR` differs from `linuxOS` only in `faults` (its silent and resolve transitions are
restricted), so every `linuxOSR` event is a `linuxOS` event (`linuxOSR_event`). This module states
that once at run level, for claims to cite (reviewer-3 carry 2):
* `toOS D`: a deployment over `linuxOSR` is one over `linuxOS` (same fields; the environment's
  named effects do not mention `faults`).
* `ownStep_toOS` / `seqView_toOS`: an own step / a v1 sequential view at `linuxOSR` is one at
  `linuxOS`.
* `seqAArch64_toOS` / `trustOSR_toOS` (burn-3 carry 3): the trusted premise at `linuxOSR`
  (`TrustOSR`, option B, the Doug item `D-LINUXOSR`) gives `Trust` at `linuxOS` for `toOS D`; so
  does `ExecSingleThread`.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1RunR
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux OSWitness.Standard
open IsaWitness.Std (State)
set_option autoImplicit false

variable {vvar vdso : VA} {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction}
  {real : Type} [SailReal real]

/-- A `linuxOSR` deployment, read over `linuxOS`: every field passes through (`Executes` included,
E1). -/
def toOS : DeploymentConstraints (linuxOSR vvar vdso fa) →
    DeploymentConstraints (linuxOS vvar vdso fa)
  | ⟨launchCfg, observers, placement, memory, envEffects, envNamed, launchFootprints,
      excludedKills, chip, agree, maintains, Executes⟩ =>
    { launchCfg, observers, placement, memory, envEffects, envNamed, launchFootprints,
      excludedKills, chip, agree, maintains, Executes := Executes }

theorem envChain_toOS {D : DeploymentConstraints (linuxOSR vvar vdso fa)}
    {tid : (linuxOSR vvar vdso fa).Tid} {k k' : (linuxOSR vvar vdso fa).K} {s p : State} (h : EnvChain (linuxOSR vvar vdso fa) D tid k s k' p) :
    EnvChain (linuxOS vvar vdso fa) (toOS D) tid k s k' p := by
  induction h with
  | done hs => exact .done hs
  | env hs he hr hsv _ ih => exact .env hs he hr hsv ih

theorem ownStep_toOS {D : DeploymentConstraints (linuxOSR vvar vdso fa)} {tid : Nat}
    {k k' : LinuxK} {s s' : State} (h : OwnStep (linuxOSR vvar vdso fa) real D tid k s k' s') :
    OwnStep (linuxOS vvar vdso fa) real (toOS D) tid k s k' s' := by
  obtain ⟨kp, p, henv, hc | ⟨t, he, hev⟩ | ⟨t, he, hev, hst⟩ | hw⟩ := h
  · exact ⟨kp, p, envChain_toOS henv, .inl hc⟩
  · exact ⟨kp, p, envChain_toOS henv, .inr (.inl ⟨t, he, linuxOSR_event vvar vdso fa hev⟩)⟩
  · exact ⟨kp, p, envChain_toOS henv,
      .inr (.inr (.inl ⟨t, he, linuxOSR_event vvar vdso fa hev, hst⟩))⟩
  · exact ⟨kp, p, envChain_toOS henv, .inr (.inr (.inr hw))⟩

/-- **Run level.** A v1 view at `linuxOSR` is a v1 view at `linuxOS`. -/
theorem seqView_toOS {D : DeploymentConstraints (linuxOSR vvar vdso fa)} {tidOf : Nat → Nat}
    {main : Nat} {x : RealRun} (h : SeqViewV1 (linuxOSR vvar vdso fa) real D tidOf main x) :
    SeqViewV1 (linuxOS vvar vdso fa) real (toOS D) tidOf main x := by
  obtain ⟨k0, ys, ks, hL, hys, hlen, hk0, hstep, kl, sl, kf, p, hkl, hsl, henv, hout⟩ := h
  exact ⟨k0, ys, ks, hL, hys, hlen, hk0,
    fun i s s' k k' a b c d => ownStep_toOS (hstep i s s' k k' a b c d),
    kl, sl, kf, p, hkl, hsl, envChain_toOS henv, hout⟩

theorem kernelStep_toOS {tidOf : Nat → Nat} {k k' : LinuxK} {st : RunStep}
    (h : KernelStep (linuxOSR vvar vdso fa) real tidOf k k' st) :
    KernelStep (linuxOS vvar vdso fa) real tidOf k k' st := by
  obtain ⟨he, r, w, y, sp, hk, t, hent, hev, rest⟩ := h
  refine ⟨he, r, w, y, sp, hk, t, hent, ?_, rest⟩
  rcases hev with h | ⟨h, hst⟩
  · exact .inl (linuxOSR_event vvar vdso fa h)
  · exact .inr ⟨linuxOSR_event vvar vdso fa h, hst⟩

/-- The trusted run shape at `linuxOSR` is the one at `linuxOS`. -/
theorem seqAArch64_toOS {D : DeploymentConstraints (linuxOSR vvar vdso fa)} {tidOf : Nat → Nat}
    {main : Nat} {x : RealRun} (h : SeqAArch64 (linuxOSR vvar vdso fa) real D tidOf main x) :
    SeqAArch64 (linuxOS vvar vdso fa) real (toOS D) tidOf main x := by
  intro hsingle
  obtain ⟨k0, seq, ks, kf, hL, ⟨hlen, hk0, hsc, hst, hn, hsp, hcyc⟩, hthr, hlast, hout⟩ := h hsingle
  refine ⟨k0, seq, ks, kf, hL, ⟨hlen, hk0, ?_, hst, hn, hsp, hcyc⟩, hthr, hlast, hout⟩
  obtain ⟨h1, h2, h3, h4⟩ := hsc
  refine ⟨fun i st hsi => ?_, h2, h3, h4⟩
  have h := h1 i st hsi
  split
  · rename_i hk; rw [hk] at h; exact h
  · rename_i r w y sp hk
    rw [hk] at h
    obtain ⟨⟨k, k', hk1, hk2, hks | hea⟩, hm⟩ := h
    · exact ⟨⟨k, k', hk1, hk2, .inl (kernelStep_toOS hks)⟩, hm⟩
    · exact ⟨⟨k, k', hk1, hk2, .inr hea⟩, hm⟩

/-- **burn-3 carry 3.** `TrustOSR` gives `Trust` at `linuxOS` over `toOS D`. -/
theorem trustOSR_toOS {D : DeploymentConstraints (linuxOSR vvar vdso fa)} {tidOf : Nat → Nat}
    {main : Nat} (h : TrustOSR vvar vdso fa real D tidOf main) :
    Trust (linuxOS vvar vdso fa) real (toOS D) tidOf main :=
  fun x hx => seqAArch64_toOS (h x hx)

theorem execSingle_toOS {D : DeploymentConstraints (linuxOSR vvar vdso fa)} {main : Nat}
    (h : ExecSingleThread (linuxOSR vvar vdso fa) D main) :
    ExecSingleThread (linuxOS vvar vdso fa) (toOS D) main := h

end OSWitness.Standard.V1RunR
