/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.Statements
public import OSWitness.Deploy.V1
public import OSWitness.Linux.OSLaws
public import OSWitness.Standard.V1Cfg
/-!
# v1 sequential view at the real instance (B6)

`v1SeqViewSound` is the spine obligation `SeqViewSound` (D1678) at `linuxOS` and `v1Deploy`, with
thread ids the hardware thread numbers, the GB10 chip, and the derived `maintains` (`V1Cfg.v1Maintains`,
D1707/D1709). `seqViewV1_resume_linux` is a consumer of it: every resume
in the view satisfies `linuxResumeInv`.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open Sail OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux
open IsaWitness.Std (State)
open OSWitness.Standard.V1Cfg (gb10Chip gb10Chip_agree v1Maintains)
set_option autoImplicit false

variable (O : OSContract) (real : Type) [SailReal real] (D : DeploymentConstraints O)
  (tidOf : Nat → O.Tid)

/-- Consumer, generic: in a sequential view, every own step that ends in a resume ends in a state
satisfying the contract's resume invariant (R1, `resumesNamed_holds`). -/
theorem ownStep_resume_inv {tid : O.Tid} {k' : O.K} {s' : State}
    {kp : O.K} {p t : State} (h : O.Event p t kp tid (.resume s' tid k')) :
    O.resumeInv s' k' tid :=
  event_resume h

/-! ## At the real v1 instance -/

section V1
variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)
  (path : List UInt8) (fp : State → List Buffer)
  (lf : ∀ s k tid, (linuxOS vvar vdso fa).launch.init s k tid →
      (∀ va, (linuxOS vvar vdso fa).threads.footprint k tid va ↔
        InBuffers ((v1LaunchCfg path fp).footprint0 s) va) ∧
      (∀ tid' va, tid' ≠ tid → ¬ (linuxOS vvar vdso fa).threads.footprint k tid' va) ∧
      (∀ va, (linuxOS vvar vdso fa).threads.syncLocs k va ↔
        InBuffers ((v1LaunchCfg path fp).syncLocs0 s) va))
  (F₀ : ArmFull.Feature → Bool)
  (Executes : RealRun → Prop)

/-- The v1 obligation at the real instance: `linuxOS`, `v1Deploy`, thread ids = hardware thread
numbers. It typechecks: this is the statement Phase B proves. -/
abbrev v1SeqViewSound (main : Nat) : Prop :=
  SeqViewSound (linuxOS vvar vdso fa) real
    (v1Deploy (linuxOS vvar vdso fa) path fp lf (gb10Chip F₀) (gb10Chip_agree F₀ _)
      (fun _ _ _ => v1Maintains) Executes) id main

/-- Consumer at the real instance: under the obligation and both trusted premises, in every
execution, every kernel event of the v1 view that resumes `main` resumes it at EL0 AArch64 with
single-step clear, mappings inside the region set, and its own PAC keys (`linuxResumeInv`). -/
theorem seqViewV1_resume_linux (main : Nat)
    (sound : v1SeqViewSound real vvar vdso fa path fp lf F₀ Executes main)
    (single : ExecSingleThread (linuxOS vvar vdso fa)
      (v1Deploy (linuxOS vvar vdso fa) path fp lf (gb10Chip F₀) (gb10Chip_agree F₀ _)
      (fun _ _ _ => v1Maintains) Executes) main)
    (trust : Trust (linuxOS vvar vdso fa) real
      (v1Deploy (linuxOS vvar vdso fa) path fp lf (gb10Chip F₀) (gb10Chip_agree F₀ _)
      (fun _ _ _ => v1Maintains) Executes) id main)
    (x : RealRun) (hx : Executes x) :
    ∃ (k0 : LinuxK) (ys : List State) (ks : List LinuxK),
      ys.map userSide = (x.states main).map userSide ∧ ks[0]? = some k0 ∧
      ∀ i s s' k k', prevState x main ys i = some s → ys[i]? = some s' → ks[i]? = some k →
        ks[i + 1]? = some k' → ∀ kp p t,
          (linuxOS vvar vdso fa).Event p t kp main (.resume s' main k') →
          linuxResumeInv s' k' main := by
  obtain ⟨k0, ys, ks, -, hys, -, hk0, -⟩ := sound single trust x hx
  exact ⟨k0, ys, ks, hys, hk0, fun _ _ _ _ _ _ _ _ _ _ _ _ h => event_resume h⟩

end V1

end OSWitness.Standard
end
