/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CallLinux
/-!
# J4 without the residency hypothesis (D-SPINE-A, Doug option A)

The spine's `silentWith` and `resolve` (`Linux/Faults.lean`) now carry the residency restriction
that `gb10FaultsR` (`V1CallLinuxR`) adds: content outside the thread's `struct rseq` is kept except
that a lazy-free byte may read 0, the kernel writes only 0 to `rseq_cs`, and no fault marks a new
page lazy-free. So `ResidencyRefined` is a theorem over the spine contract, and `linuxQuietLaws`
holds with no hypothesis beyond the thread and the footprint.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
set_option autoImplicit false

/-- `ResidencyRefined` holds for every thread of the GB10 Linux contract. -/
theorem residencyRefined (tid : Nat) : ResidencyRefined tid := by
  refine ⟨fun u k u' k' h => ?_, fun ent k k' h => ?_⟩
  · obtain ⟨_, _, hc, hcs, hlz⟩ := h
    refine ⟨fun va hva => hc va ?_, hcs, hlz⟩
    rintro ⟨a, ha, hin⟩
    exact hva a ha hin
  · obtain ⟨st, lz, sr, _, hlz, rfl⟩ := h
    exact hlz

/-- J4 unconditionally: `LinuxQuiet tid F` meets `QuietLaws` for the GB10 Linux contract. -/
theorem linuxQuietLaws_spine (vvar vdso : VA)
    (fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction) (tid : Nat)
    (F : VA → Prop) : QuietLaws (linuxOS vvar vdso fa) tid F (LinuxQuiet tid F) :=
  linuxQuietLaws tid F (residencyRefined tid)

/-! ## Interface lemmas for the card join (l6-prove; the join does not unfold `entryOf` or the
Linux fault tables) -/

/-- An entry through the IRQ vector slot (`VBAR + 0x80`, bits 8:7 of the entry PC = 1) is an IRQ. -/
theorem entryOf_kind_irq {s t : IsaWitness.Std.State} (h : t.regs._PC.extractLsb' 7 2 = 1#2) :
    (entryOf s t).kind = .irq := by
  simp [entryOf, entryKindOf, h]

/-- At the GB10 Linux contract, an asynchronous entry is never classified as emulated. -/
theorem linuxOS_async_not_emulated {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {ent : Entry} {k : LinuxK}
    {tid : Nat} (h : ent.kind ≠ .sync) :
    ¬ (linuxOS vvar vdso fa).faults.classify ent k tid .emulated := by
  simp only [linuxOS, gb10Faults, faultsEmul, faultsWith, classifyWith, h, ↓reduceIte]
  intro hc
  cases hc

end OSWitness.Standard
end
