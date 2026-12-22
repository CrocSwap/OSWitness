/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.LaunchEvidenceFacts

@[expose] public section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Linux
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Program-selected inputs, including both state-dependent buffer functions.
Image bytes, process identity and the selected footprint require independent
attribution. A PID number can be reused. -/
structure LaunchSelection where
  config : LaunchConfig
  pid : Nat
  imageDigest : Fin 32 → UInt8

/-- A normalized launcher report. Its inputs are the effective exec inputs,
including descriptors surviving close-on-exec. The pre-exec checks cover
the blocked mask, ignored signals, inherited filters and dumpable conditions.
The kernel record in LaunchEvidence separately checks the exec result. -/
structure LaunchReadback where
  pid : Nat
  imageDigest : Fin 32 → UInt8
  inputs : LaunchInputs
  blocked : BitVec 64
  ignored : BitVec 64
  filters : List (List Nat)
  dumpableAtExec : Bool
  plantHook : Bool

/-- A report is not proof that exec happened. The consuming program must
supply the selected bytes, evidence provenance and any key-route checks. -/
def LaunchReadback.Matches (r : LaunchReadback) (p : LaunchSelection) : Prop :=
  p.pid ≠ 0 ∧ r.pid = p.pid ∧ r.imageDigest = p.imageDigest ∧ r.plantHook = false ∧
  r.inputs.Matches p.config ∧ r.blocked = p.config.inheritedMask ∧
  r.ignored = p.config.inheritedIgnored ∧ r.filters = p.config.filters0 ∧
  r.dumpableAtExec = p.config.dumpable0

/-- Use the same config and inputs for the selected program, the readback
and the modeled Linux launch. Model thread IDs need not be physical PIDs. -/
structure LaunchChecks {vvar vdso : VA} {fa}
    (d : DeploymentConstraints (linuxOS vvar vdso fa))
    (p : LaunchSelection) (r : LaunchReadback) (s : State) (k : LinuxK) (tid : Nat) : Prop where
  selected : d.launchCfg = p.config
  report : r.Matches p
  evidence : LaunchEvidence vvar vdso fa d r.inputs s k tid

variable {vvar vdso : VA} {fa} {d : DeploymentConstraints (linuxOS vvar vdso fa)}
  {p : LaunchSelection} {r : LaunchReadback} {s : State} {k : LinuxK} {tid : Nat}

theorem LaunchChecks.footprint (h : LaunchChecks d p r s k tid) (va : VA) :
    (linuxOS vvar vdso fa).threads.footprint k tid va ↔ InBuffers (p.config.footprint0 s) va := by
  rw [← h.selected]
  exact h.evidence.footprint va

theorem LaunchChecks.sync (h : LaunchChecks d p r s k tid) (va : VA) :
    (linuxOS vvar vdso fa).threads.syncLocs k va ↔ InBuffers (p.config.syncLocs0 s) va := by
  rw [← h.selected]
  exact h.evidence.2.2.2.2.2.2.2 va

theorem LaunchChecks.mask (h : LaunchChecks d p r s k tid) :
    k.sig.blocked tid = r.blocked := by
  rw [h.evidence.2.2.2.1.2.2.1, h.selected]
  exact h.report.2.2.2.2.2.1.symm

theorem LaunchChecks.reject_footprint (bad : d.launchCfg.footprint0 s ≠ p.config.footprint0 s) :
    ¬ LaunchChecks d p r s k tid :=
  fun h => bad (congrArg (fun cfg => cfg.footprint0 s) h.selected)

theorem LaunchReadback.reject_pid (bad : r.pid ≠ p.pid) : ¬ r.Matches p :=
  fun h => bad h.2.1

theorem LaunchReadback.reject_plant (bad : r.plantHook = true) : ¬ r.Matches p :=
  fun h => Bool.false_ne_true (h.2.2.2.1.symm.trans bad)

end OSWitness.Standard
end
