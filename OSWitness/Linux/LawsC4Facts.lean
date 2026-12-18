/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Faults
public import OSWitness.Linux.LaunchWitness
public import OSWitness.Linux.OS
public import OSWitness.Contract.LawsC4
/-!
# The C4 laws for Linux (Doug D2167)

`SilentConfined` (Faults N1) holds because `silentWith` keeps content outside the thread's rseq
kernel fields, except lazy-free bytes that read as zero (`ContentKept`, D-SPINE-A).
`linuxOS_lawsC4` is the bundle. `linuxOS_silent_changes` is the D2049 witness: a concrete Linux
silent event that changes content (a lazy-free, non-resident byte reclaimed to zero), so the law's
premise is met with a real change.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-- Faults N1: a Linux silent event changes content only in the thread's rseq kernel fields, or by
zeroing lazy-free bytes. -/
theorem linuxOS_silentConfined : (linuxOS vvar vdso fa).SilentConfined := by
  intro u k tid u' k' h va hne
  obtain ⟨_, _, hkept, _, _⟩ := h
  by_cases hk : ∃ a, k.rseqReg tid = some a ∧ InBuffersT (linuxRseq a.1).kernelFields va
  · obtain ⟨a, ha, hin⟩ := hk
    refine .inl ⟨linuxRseq a.1, ?_, hin⟩
    show (k.rseqReg tid).map (fun a => linuxRseq a.1) = some (linuxRseq a.1)
    rw [ha]; rfl
  · rcases hkept va hk with h1 | h2
    · exact absurd h1 hne
    · exact .inr h2

theorem linuxOS_lawsC4 : (linuxOS vvar vdso fa).LawsC4 :=
  ⟨linuxOS_silentConfined vvar vdso fa⟩

/-- D2049 witness: a Linux silent event that changes user-visible content. From a launch state, take
every byte non-resident and lazy-free, stored as `1`, with no rseq registration; the event reclaims
the stored bytes to `0`. -/
theorem linuxOS_silent_changes : ∃ u k tid u' k' va,
    (linuxOS vvar vdso fa).faults.silent u k tid u' k' ∧
    (linuxOS vvar vdso fa).space.content k' u' va ≠
      (linuxOS vvar vdso fa).space.content k u va := by
  obtain ⟨s, k0, tid, -⟩ := B5Witness.linuxLaunch_init_admits
  let u : UserSide := { userSide s with mem := fun _ => none }
  let k : LinuxK :=
    { k0 with
      stored := fun _ => some 1#8
      lazyFree := fun _ => True
      rseqReg := fun _ => none }
  let k' : LinuxK := { k with stored := (fun _ => some 0#8) }
  refine ⟨u, k, tid, u, k', 0#64, ⟨?_, ⟨fun _ => some 0#8, k.lazyFree, silentK_of_writable _ trivial trivial⟩,
    fun _ _ => .inr ⟨trivial, rfl⟩, fun a ha => ?_, fun _ h' => h'⟩, ?_⟩
  · show RseqUpdate ((k.rseqReg tid).map fun a => linuxRseq a.1) u u
    rfl
  · cases ha
  · show (some 0#8 : Option (BitVec 8)) ≠ some 1#8
    decide

end OSWitness.Linux
end
