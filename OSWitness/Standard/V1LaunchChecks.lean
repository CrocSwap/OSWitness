/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.LaunchReadback
public import OSWitness.Standard.V1LaunchEvidence

@[expose] public section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Model occupancy for the single-argument v1 route only. This does not
authorize a launch with an extra key argument or an inherited key fd. -/
theorem v1LaunchChecks (vvar vdso : VA) (fa) (path : List UInt8)
    (fp : State → List Buffer) (chip agree mt runs) (digest : Fin 32 → UInt8)
    (pid : Nat) (nonzero : pid ≠ 0) :
    ∃ r s k tid, LaunchChecks
      (v1Deploy (linuxOS vvar vdso fa) path fp chip agree mt runs)
      ⟨v1LaunchCfg path fp, pid, digest⟩ r s k tid := by
  obtain ⟨s, k, tid, h⟩ := v1LaunchEvidence vvar vdso fa path fp chip agree mt runs
  exact ⟨⟨pid, digest, _, 0, 0, [], true, false⟩, s, k, tid, rfl,
    ⟨nonzero, rfl, rfl, rfl, h.1, rfl, rfl, rfl, rfl⟩, h⟩

theorem v1_reject_inherited_ignore (path : List UInt8) (fp : State → List Buffer)
    (pid : Nat) (digest : Fin 32 → UInt8) (r : LaunchReadback) (bad : r.ignored = 6#64) :
    ¬ r.Matches ⟨v1LaunchCfg path fp, pid, digest⟩ :=
  fun h => (by decide : 6#64 ≠ 0#64) (bad.symm.trans h.2.2.2.2.2.2.1)

end OSWitness.Standard
end
