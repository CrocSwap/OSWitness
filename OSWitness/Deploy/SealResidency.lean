/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Deploy.RunHistory
public import OSWitness.Machine.Views

@[expose] public noncomputable section
namespace OSWitness.Deploy.SealResidency
open OSWitness.Machine IsaWitness.Std.Translate
open IsaWitness.Std (State)
set_option autoImplicit false

/-- Linux 4 KiB page number in the lower user address space. Selection
uses the low 56 bits so a tagged alias cannot escape coverage. The actual
translation uses the original address and the configured TBI and TBID settings.
The caller supplies the address-space scope and page-number convention. -/
def page (va : VA) : Nat := (va.toNat % 2^56) / 4096

/-- Raw per-occurrence observations. The page indices of live, locked and
frame are virtual page numbers. The RAM inventory uses physical frame numbers.
Access includes attempts, even when the translation fails. An access spanning
pages must be represented on each page it touches.

OPEN: the deployment supplies complete histories, access and page selections,
their attribution to this run, and trustworthy frame and RAM observations.
The program separately owes coverage of its footprint by live locks. -/
structure Inputs where
  live : Nat → RunPoint → Nat → Bool
  locked : Nat → RunPoint → Nat → Bool
  frame : Nat → RunPoint → Nat → Option Nat
  inRam : Nat → RunPoint → Nat → Bool
  access : Nat → RunPoint → VA → Access → Prop

/-- Recover the physical byte from the actual EL0 leaf. A permission fault
can have a leaf. Missing configuration and walks without a leaf fail here. -/
def backing (s : State) (va : VA) (a : Access) : Option Nat := do
  let c ← cfgAt s va
  let (level, _, desc, _) ← (translate c (memOf s) a va).leaf
  pure (c.outputAddr level (c.leafBase level desc.toNat) desc.toNat va)

def Selected (input : Inputs) (tid : Nat) (pos : RunPoint) (vpn : Nat) : Prop :=
  input.live tid pos vpn = true ∧ input.locked tid pos vpn = true

/-- Linux does not guarantee this at every point: while it moves a page, the page has no entry for a
moment, and an access faults and waits. Require RAM backing even at a point with no user access. Every attempt
on the selected page must reach that point's frame with the right offset. -/
def AtState (input : Inputs) (tid : Nat) (pos : RunPoint) (s : State) : Prop :=
  ∀ vpn, Selected input tid pos vpn →
    ∃ pfn, input.frame tid pos vpn = some pfn ∧ input.inRam tid pos pfn = true ∧
      ∀ va a, page va = vpn → input.access tid pos va a →
        backing s va a = some (pfn * 4096 + va.toNat % 4096)

/-- Reject dangling observations, even when another demand is valid. -/
def Indexed (h : RunHistory) (input : Inputs) : Prop :=
  ∀ tid pos, ((∃ vpn, Selected input tid pos vpn) ∨
    (∃ va a, input.access tid pos va a)) → ∃ s, h.atPoint tid pos = some s

/-- Require a real demand in the selected scope, which may begin after
launch. Frame identity can change across points, including during migration.
Endpoint samples do not supply the intervening observations. -/
def Holds (h : RunHistory) (input : Inputs) : Prop :=
  (∃ tid pos s va a, h.atPoint tid pos = some s ∧ Selected input tid pos (page va) ∧
    input.access tid pos va a ∧ (a.read || a.write || a.fetch) = true) ∧
  Indexed h input ∧ h.Throughout (AtState input)

end OSWitness.Deploy.SealResidency
end
