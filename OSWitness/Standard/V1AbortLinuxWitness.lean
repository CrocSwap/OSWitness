/- SPDX-License-Identifier: Apache-2.0 -/
module
public import OSWitness.Standard.V1AbortLinux
public import OSWitness.Linux.LaunchWitness
/-!
# Witnesses of `Standard.V1AbortLinux` (D2376 V1; reviewer-2 C1)

Each hypothesis-bearing statement of `V1AbortLinux` at a point where its hypotheses hold together.
The kernel state is the Linux launch state (`B5Witness.linuxLaunch_init_admits`); the entries are an
EL0 data abort (`EC 0x24`, a read at `0x1000`) and an IRQ entry. `entryOf_abort`'s witness is a
recorded abort entry, from D2376 V2d's isaw export (a concrete `(s, t)` pair); it is not stated
here.
-/
@[expose] public noncomputable section
namespace OSWitness.Standard.V1AbortLinuxWitness
open OSWitness.Machine OSWitness.Contract OSWitness.Linux OSWitness.Standard
set_option autoImplicit false

/-- An EL0 data abort entry: a read of `0x1000`, returning to `0x400000`. -/
def dataAbortEntry : Entry :=
  { kind := .sync, ec := 0x24#6, esr := 0x92000007#64, far := 0x1000#64, svc := none,
    returnPC := 0x400000#64 }

/-- An IRQ entry. -/
def irqEntry : Entry :=
  { kind := .irq, ec := 0#6, esr := 0#64, far := 0#64, svc := none, returnPC := 0x400000#64 }

/-- No seccomp filter. -/
def noFilter : List (List Nat) → Nat → (Fin 6 → BitVec 64) → SeccompAction :=
  fun _ _ _ => .allow

/-- `abort_not_svc`'s hypothesis holds at the data abort entry. -/
theorem abort_not_svc_witness : AbortEC dataAbortEntry.ec := .inr rfl

/-- `linuxOS_abort_not_emulated`'s hypotheses hold at the data abort entry, at the launch state. -/
theorem linuxOS_abort_not_emulated_witness :
    ∃ (k : LinuxK) (ent : Entry), ent.kind = .sync ∧ AbortEC ent.ec ∧
      ¬ (linuxOS 0 0 noFilter).faults.classify ent k (1 : Nat) .emulated := by
  obtain ⟨_, k, _, _⟩ := B5Witness.linuxLaunch_init_admits
  exact ⟨k, dataAbortEntry, rfl, .inr rfl, linuxOS_abort_not_emulated rfl (.inr rfl)⟩

/-- `linuxOS_not_emulated_of_kind_or_abort`, asynchronous branch: an IRQ entry. -/
theorem not_emulated_async_witness :
    ∃ (k : LinuxK) (ent : Entry), ent.kind ≠ .sync ∧
      ¬ (linuxOS 0 0 noFilter).faults.classify ent k (1 : Nat) .emulated := by
  obtain ⟨_, k, _, _⟩ := B5Witness.linuxLaunch_init_admits
  exact ⟨k, irqEntry, by decide, linuxOS_not_emulated_of_kind_or_abort (.inl (by decide))⟩

/-- `linuxOS_not_emulated_of_kind_or_abort`, abort branch: the data abort entry. -/
theorem not_emulated_abort_witness :
    ∃ (k : LinuxK) (ent : Entry), (ent.kind = .sync ∧ AbortEC ent.ec) ∧
      ¬ (linuxOS 0 0 noFilter).faults.classify ent k (1 : Nat) .emulated := by
  obtain ⟨_, k, _, _⟩ := B5Witness.linuxLaunch_init_admits
  exact ⟨k, dataAbortEntry, ⟨rfl, .inr rfl⟩,
    linuxOS_not_emulated_of_kind_or_abort (.inr ⟨rfl, .inr rfl⟩)⟩

end OSWitness.Standard.V1AbortLinuxWitness
end
