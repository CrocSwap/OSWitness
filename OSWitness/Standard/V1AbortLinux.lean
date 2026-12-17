/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1CallLinuxA
/-!
# EL0 aborts at the Linux contract: never emulated, never an SVC (D2376 V1)

D2376 (the base card tolerates page migration): an own step of the card may end in a synchronous
EL0 abort (a translation or access-flag fault on a page being migrated) exactly as it ends in an
IRQ entry. `OwnStep` is cause-agnostic, and `V1Join.resume_quiet` already keeps the view on `F` for
any non-SVC, non-emulated event that resumes the thread (`QuietLaws.resolve` covers the resolved
fault). What the card's join needs at such an entry are its two side conditions (`hNoSvc`,
`hNoEmu`), which today it discharges only for asynchronous entries
(`linuxOS_async_not_emulated`):
* `entryOf_abort`: an entry through the synchronous vector slot (bits 8:7 of the entry PC = 0)
  whose `ESR.EC` is an instruction abort (`0x20`) or a data abort (`0x24`) from a lower EL is a
  synchronous entry with that EC (the sibling of `V1CallLinuxA.entryOf_kind_irq`);
* `abort_not_svc`: such an entry is not an SVC (`EC ≠ 0x15`);
* `linuxOS_abort_not_emulated`: at the GB10 Linux contract it is never classified as emulated
  (`classifyWith` classifies an abort by its region: resolved or a signal);
* `linuxOS_not_emulated_of_kind_or_abort`: the card's `hNoEmu` from either an asynchronous entry
  or an abort entry.

Scope (reviewer-2 LOW): `AbortEC` is only the lower-EL instruction and data aborts, the faults a
non-resident (migrating, reclaimed) page raises. It does NOT cover the other EL0 synchronous
exceptions (PC alignment `0x22`, SP alignment `0x26`, watchpoints, ...), which no residency change
causes. Witnesses: `V1AbortLinuxWitness`.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard
open OSWitness.Machine OSWitness.Contract OSWitness.Linux
set_option autoImplicit false

/-- An EL0 abort's `ESR.EC`: an instruction abort (`0x20`) or a data abort (`0x24`) from a lower
Exception level. -/
def AbortEC (ec : BitVec 6) : Prop := ec = 0x20#6 ∨ ec = 0x24#6

/-- **An entry through the synchronous vector slot with an abort EC is a synchronous abort
entry.** -/
theorem entryOf_abort {s t : IsaWitness.Std.State} (hpc : t.regs._PC.extractLsb' 7 2 = 0#2)
    (hec : AbortEC ((IsaWitness.Std.Release.Boundary.entryReceipt s t).1.extractLsb' 26 6)) :
    (entryOf s t).kind = .sync ∧ AbortEC (entryOf s t).ec := by
  refine ⟨by simp [entryOf, entryKindOf, hpc], ?_⟩
  simpa [entryOf] using hec

/-- An abort entry is not an SVC. -/
theorem abort_not_svc {ent : Entry} (h : AbortEC ent.ec) : ent.ec ≠ 0x15#6 := by
  rcases h with h | h <;> rw [h] <;> decide

/-- **At the GB10 Linux contract, an EL0 abort is never classified as emulated.** -/
theorem linuxOS_abort_not_emulated {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {ent : Entry}
    {k : LinuxK}
    {tid : Nat} (hs : ent.kind = .sync) (h : AbortEC ent.ec) :
    ¬ (linuxOS vvar vdso fa).faults.classify ent k tid .emulated := by
  have hfa : (faultAccess ent).isSome := by
    rcases h with h | h <;> simp [faultAccess, hs, h]
  obtain ⟨⟨va, acc⟩, hva⟩ := Option.isSome_iff_exists.1 hfa
  simp only [linuxOS, gb10Faults, faultsEmul, faultsWith, classifyWith, hs, ↓reduceIte, hva]
  intro hc
  rcases hc with ⟨-, hc | hc | ⟨-, hc⟩⟩ | ⟨-, hc⟩ <;> cases hc

/-- **The card's `hNoEmu`**, from an asynchronous entry or a synchronous abort entry. -/
theorem linuxOS_not_emulated_of_kind_or_abort {vvar vdso : VA}
    {fa : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction} {ent : Entry}
    {k : LinuxK}
    {tid : Nat} (h : ent.kind ≠ .sync ∨ (ent.kind = .sync ∧ AbortEC ent.ec)) :
    ¬ (linuxOS vvar vdso fa).faults.classify ent k tid .emulated := by
  rcases h with h | ⟨hs, ha⟩
  · exact linuxOS_async_not_emulated h
  · exact linuxOS_abort_not_emulated hs ha

end OSWitness.Standard
end
