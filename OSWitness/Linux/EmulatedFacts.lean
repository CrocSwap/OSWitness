/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Emulated
/-!
# C3-2 for Linux: `MidrIn`, `EmulatedUniform`, `EmulatedTotal`, and negatives
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable {midrs : List (BitVec 64)} {idValue : SysRegId → BitVec 64} {ctr : BitVec 64}
  {rseqOf : LinuxK → Nat → Option RseqReg}

theorem midrIn : (faultsEmul midrs idValue ctr rseqOf).MidrIn midrs := by
  intro ent k v h hv
  simpa [faultsEmul, faultsWith, emulatedValueWith, h] using hv

theorem emulatedUniform : (faultsEmul midrs idValue ctr rseqOf).EmulatedUniform := by
  intro ent ent' k k' v v' hr hm h h'
  simp only [faultsEmul, faultsWith, emulatedValueWith, ← hr, hm, ite_false] at h h'
  rw [h, h']

theorem emulatedTotal (ne : midrs ≠ []) : (faultsEmul midrs idValue ctr rseqOf).EmulatedTotal := by
  intro ent k _ _
  simp only [faultsEmul, faultsWith, emulatedValueWith]
  split
  · cases midrs with
    | nil => exact absurd rfl ne
    | cons m ms => exact ⟨m, List.mem_cons_self⟩
  · exact ⟨_, rfl⟩

/-! ## Negatives -/

/-- An emulated `MPIDR_EL1` read never gives a core's real affinity (only bit 31): F6. -/
theorem mpidr_hides_affinity {ent : Entry} {k : LinuxK} {v : BitVec 64}
    (h : sysRegOf ent = mpidrId) (hv : emulatedValueWith midrs idValue ctr ent k v) :
    v = mpidrSafe := by
  simpa [emulatedValueWith, uniformValue, h, midrId, mpidrId] using hv

/-- On GB10 an emulated `MIDR_EL1` read is one of the two core types, never a third value. -/
theorem gb10_midr_two {ent : Entry} {k : LinuxK} {v : BitVec 64} (h : sysRegOf ent = midrId)
    (hv : emulatedValueWith gb10Midrs idValue ctr ent k v) : v = midrA725 ∨ v = midrX925 := by
  simpa [emulatedValueWith, h, gb10Midrs] using hv

/-- A trapped write (MSR) is never emulated. -/
theorem msr_not_emulated {ent : Entry} (w : ent.esr.getLsbD 0 = false) : ¬ emulates ent := by
  rintro ⟨⟨_, r⟩, _⟩
  rw [w] at r
  cases r

/-- CRm = 1 of the ID space (the AArch32 ID registers, `ID_PFR0_EL1` ...) is not emulated. -/
theorem crm1_not_emulated {ent : Entry} (h : (sysRegOf ent).crm = 1) (o1 : (sysRegOf ent).op1 = 0) :
    ¬ emulates ent := by
  rintro ⟨_, e | e⟩
  · simp [idSpaceEmulated, h] at e
  · have := congrArg SysRegId.op1 e
    simp [ctrId, o1] at this

end OSWitness.Linux
end
