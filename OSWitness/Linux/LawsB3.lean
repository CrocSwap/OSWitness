/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Linux.Faults
public import OSWitness.Linux.OS
public import OSWitness.Linux.FaultsFacts
public import OSWitness.Linux.VdsoFacts
/-!
# B3's laws for `linuxOS`: `FaultsByRegion`, `StepsKeepOutput`, `ResidencyFrame`

For sve-v to wire into `linuxOS_laws` (B6). Faults resolve and silent events change only
residency (and the stack reserve); deliver, sigreturn and dequeue change only the signal state
(`SigOnly`); save and park change only the saved registers and the wait state. None of them
touches the written objects that `Output` reads.
-/
@[expose] public section
namespace OSWitness.Linux
open OSWitness.Machine OSWitness.Contract
open IsaWitness.Std (State)
set_option autoImplicit false

variable (vvar vdso : VA) (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction)

/-- C3-1 (A-F1) for `linuxOS`. -/
theorem linuxOS_faultsByRegion : (linuxOS vvar vdso fa).FaultsByRegion :=
  faultsByRegion rfl rfl HEq.rfl HEq.rfl

private theorem output_sigOnly {k k' : LinuxK} (h : SigOnly k k') :
    linuxExits.stdout k' = linuxExits.stdout k ∧ linuxExits.stderr k' = linuxExits.stderr k := by
  obtain ⟨s, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- The kernel steps that are not calls keep the output (stdout, stderr written bytes). -/
theorem linuxOS_stepsKeepOutput : (linuxOS vvar vdso fa).StepsKeepOutput := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro u k tid sig u' k' h
    simp only [linuxOS, linuxSignals, deliverWith] at h
    have hs : SigOnly k k' := by
      split at h
      · exact h.2.1
      · simp only [HandlerEntry] at h
        repeat (first | exact h.1 | exact h | obtain ⟨_, h⟩ := h)
    obtain ⟨h1, h2⟩ := output_sigOnly hs
    simp only [OSContract.Output, linuxOS, h1, h2]
  · rintro u k tid u' k' ⟨_, ⟨st, lz, hK⟩, _⟩
    rcases silentK_sig hK with rfl | ⟨s, rfl⟩ <;> rfl
  · rintro ent k tid k' ⟨st, lz, sr, _, _, rfl⟩; rfl
  · intro u k tid u' k' h
    simp only [linuxOS, linuxSignals, sigreturnWith] at h
    have hs : SigOnly k k' := by
      repeat (first | exact h.1 | exact h | obtain ⟨_, h⟩ := h)
    obtain ⟨h1, h2⟩ := output_sigOnly hs
    simp only [OSContract.Output, linuxOS, h1, h2]
  · intro k tid sig k' h
    simp only [linuxOS, linuxSignals, dequeueWith] at h
    obtain ⟨h1, h2⟩ := output_sigOnly h.1
    simp only [OSContract.Output, linuxOS, h1, h2]

/-- A signal from outside changes only pending signals. -/
theorem linuxOS_arrivalsFramed : (linuxOS vvar vdso fa).ArrivalsFramed := by
  rintro k k' ⟨n, to, added, -, -, -, rfl⟩
  exact ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl, fun _ => rfl,
    fun h => ⟨h.nodup⟩⟩

/-- E-1 for `linuxOS`: a residency change sets `stored`/`lazyFree` and keeps the rest. -/
theorem linuxOS_residencyFrame : (linuxOS vvar vdso fa).ResidencyFrame := by
  intro k st lz
  refine ⟨fun _ => rfl, fun _ => Iff.rfl, fun _ => rfl, fun _ => Iff.rfl, rfl, rfl, rfl,
    fun _ => ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl⟩, fun _ => Iff.rfl, fun _ => rfl,
    fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, ?_⟩
  show (provided vvar).kernelRegions _ = (provided vvar).kernelRegions k
  rw [provided_kernelRegions]; rfl

end OSWitness.Linux
end
