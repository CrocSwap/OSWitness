/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.LaunchEvidenceFacts
public import OSWitness.Standard.V1LaunchK
public import OSWitness.Linux.LaunchWitness

public section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Contract OSWitness.Deploy OSWitness.Deploy.V1 OSWitness.Linux
open OSWitness.Standard.V1LaunchK
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Model occupancy with stdin added to the two output descriptors,
the v1 stack limit, and the launch footprint assigned to this thread.
The image, input bytes and footprint selection still need caller evidence. -/
theorem v1LaunchEvidence (vvar vdso : VA) (fa) (path : List UInt8)
    (fp : State → List Buffer) (chip agree mt runs) :
    ∃ s k tid, LaunchEvidence vvar vdso fa
      (v1Deploy (linuxOS vvar vdso fa) path fp chip agree mt runs)
      ⟨[path], [], [0, 1, 2], fun r => if r = 3 then (8192 * 1024, 2 ^ 64 - 1) else (0, 0), []⟩
      s k tid := by
  classical
  obtain ⟨s, old, tid, hr, _, hb, bt, dit, ssbs, _⟩ := B5Witness.linuxLaunch_init_admits
  let k := { launchKFor s tid with
    fds := fun fd => if fd = 0 then some ⟨0, true, false⟩ else (launchKFor s tid).fds fd
    rlimits := fun r => if r = 3 then (8192 * 1024, 2 ^ 64 - 1) else (0, 0)
    owner := fun va => if InBuffers (fp s) va then some tid else none }
  refine ⟨s, k, tid, ⟨rfl, rfl, rfl, rfl, ?_⟩, ?_, fun _ _ _ _ => rfl,
    launchKFor_launchCfgK path fp s tid, ?_, ?_⟩
  · intro r soft hard mem
    change (r, soft, hard) ∈ [(3, 8192 * 1024, 2 ^ 64 - 1)] at mem
    have eq := List.mem_singleton.mp mem
    cases eq
    rfl
  · intro fd
    change (k.fds fd).isSome = true ↔ fd ∈ [0, 1, 2]
    simp only [k, launchKFor, List.mem_cons, List.not_mem_nil]
    by_cases a : fd = 0 <;> by_cases b : fd = 1 <;> by_cases c : fd = 2 <;> simp [a,b,c]
  · have regs : LaunchRegs (userRegs s) (launchAuxv (userRegs s).pc) := by
      unfold LaunchRegs at hr ⊢
      obtain ⟨a,b,c,d,e,f,g,h,i,j,l,m,_⟩ := hr
      exact ⟨a,b,c,d,e,f,g,h,i,j,l,m, fun _ => launchAuxv_entry _⟩
    have shape := launchKFor_launchK s tid
    exact ⟨regs, ⟨rfl, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, shape.2.2.2.2.2⟩,
      hb, bt, dit, ssbs, rfl⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro va
      change ((if InBuffers (fp s) va then some tid else none) = some tid ∧ ¬ False) ↔
        InBuffers (fp s) va
      by_cases inside : InBuffers (fp s) va <;> simp [inside]
    · intro other va ne own
      have eq : (if InBuffers (fp s) va then some tid else none) = some other := own.1
      split at eq
      · exact ne (Option.some.inj eq).symm
      · contradiction
    · intro va
      change False ↔ InBuffers [] va
      simp [InBuffers]

end OSWitness.Standard
end
