/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Cycle.Interface.Vocab

/-!
# D2930: Low-half translation-table walks and non-fetch leaf pages in System RAM

Deployment predicates approved by Doug (D2930) for the two baseline universal low-half
memory-cover obligations:
- `D-LINUXMAP-WALK-ALL` (`WalkAllRamOn` / `WalkAllRam`): every 8-byte descriptor read of
  every low-half (`va.getLsbD 55 = false`) EL0 TTBR0 walk lies in the declared System RAM
  domain `ram` (inside `M-MEMCOVER-GB10`, hence non-MMIO and `< 2 ^ 38`).
- `D-LINUXMAP-PAGES-ALL` (`PagesAllRamOn` / `PagesAllRam`): all 4096 bytes of every
  4 KiB page output by any low-half (`va.getLsbD 55 = false`) non-fetch `.ok` translation
  alternative lie in `ram` (covering ordinary VMAs and `[vvar]`/`[vdso]` kernel static data).

Upper-half (`va.getLsbD 55 = true`) walks and `.ok` alternatives are vacuously empty under
`EL0E0pd1` + `FEAT_RME = false` (proved in CertiFFI `MemoryCover`).
-/

@[expose] public noncomputable section
namespace OSWitness.Deploy.LinuxMapAll
open IsaWitness.Std (State)
open IsaWitness.Std.Cycle (pageBase)
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- Ordinary (non-MMIO, below `2 ^ 38`) physical byte address — implied by `Gb10Ram.InRam`. -/
def OrdinaryPa (a : Nat) : Prop :=
  isMMIO a = false ∧ a < 2 ^ 38

/-- `D-LINUXMAP-WALK-ALL` parameterized over a card-declared System RAM domain `ram`. -/
def WalkAllRamOn (ram : Nat → Prop) (s : State) : Prop :=
  ∀ (va : BitVec 64) c, va.getLsbD 55 = false → cfgAt s va = some c →
    ∀ a : Access,
    ∀ d ∈ (translate c (memOf s) a va).reads,
      ∀ i < 8, ram (d + i)

/-- `D-LINUXMAP-PAGES-ALL` parameterized over a card-declared System RAM domain `ram`. -/
def PagesAllRamOn (ram : Nat → Prop) (s : State) : Prop :=
  ∀ (va : BitVec 64) c, va.getLsbD 55 = false → cfgAt s va = some c →
    ∀ a : Access, a.fetch = false →
    ∀ alt ∈ (translate c (memOf s) a va).alts,
    ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp →
      ∀ i < 4096, ram (pageBase pa + i)

/-- State-level `D-LINUXMAP-WALK-ALL` predicate: every low-half TTBR0 walk descriptor byte is
ordinary (non-MMIO, `< 2 ^ 38`). -/
def WalkAllRam (s : State) : Prop := WalkAllRamOn OrdinaryPa s

/-- State-level `D-LINUXMAP-PAGES-ALL` predicate: every byte of every low-half non-fetch `.ok`
leaf page is ordinary (non-MMIO, `< 2 ^ 38`). -/
def PagesAllRam (s : State) : Prop := PagesAllRamOn OrdinaryPa s

theorem WalkAllRamOn.mono {ram₁ ram₂ : Nat → Prop} {s : State}
    (hsub : ∀ a, ram₁ a → ram₂ a) (h : WalkAllRamOn ram₁ s) : WalkAllRamOn ram₂ s :=
  fun va c hlo hc a d hd i hi => hsub _ (h va c hlo hc a d hd i hi)

theorem PagesAllRamOn.mono {ram₁ ram₂ : Nat → Prop} {s : State}
    (hsub : ∀ a, ram₁ a → ram₂ a) (h : PagesAllRamOn ram₁ s) : PagesAllRamOn ram₂ s :=
  fun va c hlo hc a hf alt halt pa attrs nG gp hok i hi =>
    hsub _ (h va c hlo hc a hf alt halt pa attrs nG gp hok i hi)

end OSWitness.Deploy.LinuxMapAll
end
