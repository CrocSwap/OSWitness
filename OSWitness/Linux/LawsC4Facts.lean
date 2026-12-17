/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.OS
public import OSWitness.Contract.LawsC4
/-!
# The C4 laws for Linux (Doug D2167, pieces P2/P4)

`linuxWait`: the Linux wait keys are `LinuxK.waiting`. `ParkWaits` holds because `linuxThreads.park`
sets exactly the parked thread's key (`Linux/Threads`). `SilentConfined` (Faults N1) holds because
`silentWith` keeps content outside the thread's rseq kernel fields, except lazy-free bytes that read
as zero (`ContentKept`, D-SPINE-A).

`WaitingNotResumed` is not proved here: it is false for `linuxOS` until `SwitchFrom` only picks
runnable threads (P4).
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-- The Linux wait keys. -/
def linuxWait : ThreadWait (linuxOS vvar vdso fa) := ⟨fun k t => k.waiting t⟩

theorem linuxOS_parkWaits : (linuxWait vvar vdso fa).ParkWaits := by
  intro k tid w
  refine ⟨?_, fun t h => ?_⟩
  · exact ite_eq_left rfl
  · exact ite_eq_right h

/-- Faults N1: a Linux silent event changes content only in the thread's rseq kernel fields, or by
zeroing lazy-free bytes. -/
theorem linuxOS_silentConfined : (linuxOS vvar vdso fa).SilentConfined := by
  intro u k tid u' k' h va hne
  obtain ⟨_, _, hkept, _, _⟩ := h
  by_cases hk : ∃ a, k.rseqReg tid = some a ∧ InBuffers (linuxRseq a.1).kernelFields va
  · obtain ⟨a, ha, hin⟩ := hk
    refine .inl ⟨linuxRseq a.1, ?_, hin⟩
    show (k.rseqReg tid).map (fun a => linuxRseq a.1) = some (linuxRseq a.1)
    rw [ha]; rfl
  · rcases hkept va hk with h1 | h2
    · exact absurd h1 hne
    · exact .inr h2

/-- Non-vacuity of `SilentConfined`: with no rseq registration, the event that changes nothing is
a Linux silent event. -/
theorem linuxOS_silent_quiet (u : UserSide) (k : LinuxK) (tid : Nat) (h : k.rseqReg tid = none) :
    (linuxOS vvar vdso fa).faults.silent u k tid u k := by
  refine ⟨?_, ⟨k.stored, k.lazyFree, rfl⟩, fun _ _ => .inl rfl, fun a ha => ?_, fun _ h' => h'⟩
  · show RseqUpdate ((k.rseqReg tid).map fun a => linuxRseq a.1) u u
    rw [h]; rfl
  · rw [h] at ha; cases ha

end OSWitness.Linux
end
